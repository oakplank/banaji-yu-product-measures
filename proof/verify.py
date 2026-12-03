"""Rebuild the proof in an empty directory with Python 3.10+, Git and elan."""
import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import nullcontext
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.request import Request, urlopen
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
UPSTREAM_AUDITS = [
    "ExactOverlaps.Entropy.exists_sufficient_inverse_entropy",
    "FractalGeometry.Hochman.entropyGrowth_of_offset",
]
FINAL = "BanajiYu.conjecture46_proved"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checked(cmd, cwd, env=None, timeout=900):
    process = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding="utf8", timeout=timeout)
    if process.returncode:
        raise RuntimeError(f"{Path(cmd[0]).name} exited {process.returncode}\n{process.stdout}")
    return process.stdout


def verify_audits(output, names):
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    pure = re.findall(r"'([^']+)' does not depend on any axioms", output)
    used = {a.strip() for _, axioms in rows for a in axioms.split(",") if a.strip()}
    if used - ALLOWED:
        raise ValueError(f"Unexpected axioms: {used - ALLOWED}")
    found = Counter(pure + [name for name, _ in rows])
    for expected in names:
        matches = [name for name in found if name == expected or name.endswith("." + expected)]
        if len(matches) != 1:
            raise ValueError(f"Missing or ambiguous audit: {expected}")
        key = matches[0]
        found[key] -= 1
        if not found[key]:
            del found[key]
    if found:
        raise ValueError(f"Unexpected audit rows: {dict(found)}")
    return sorted(used)


def get_upstream(manifest, target):
    repo = manifest["upstream_repository"]
    commit = manifest["upstream_commit"]
    req = Request(f"https://codeload.github.com/{repo}/zip/{commit}",
                  headers={"User-Agent": "banaji-yu-product-measures"})
    with urlopen(req, timeout=90) as response:
        data = response.read(32 * 1024**2 + 1)
    if len(data) > 32 * 1024**2:
        raise ValueError("Upstream archive exceeds the expected size")
    target.write_bytes(data)


def build(area, args):
    manifest = json.loads((HERE / "manifest.json").read_bytes())
    modules = manifest["modules"]
    local = {name for name, row in modules.items() if "upstream_path" not in row}
    if {p.stem for p in (HERE / "src").glob("*.lean")} != local:
        raise ValueError("Local sources do not match the manifest")
    if len(local) != 283 or len(modules) - len(local) != 155:
        raise ValueError("Unexpected source count")

    project = args.cache.resolve()
    packages = project / ".lake/packages"
    library_paths = []
    for package in json.loads((HERE / "lake-manifest.json").read_bytes())["packages"]:
        pkg = packages / package["name"]
        rev = checked(["git", "rev-parse", "HEAD"], pkg).strip()
        if rev != package["rev"]:
            raise ValueError(f"Wrong dependency revision for {package['name']}: {rev}")
        lib = pkg / ".lake/build/lib/lean"
        if lib.is_dir():
            library_paths.append(lib)
    lean = args.lean.resolve() if args.lean else Path(checked(["elan", "which", "lean"], HERE).strip())
    version = checked([lean, "--version"], HERE).strip()
    if not version.startswith("Lean (version 4.35.0-rc2,"):
        raise ValueError(version)
    print(version, flush=True)

    source = area / "build"
    logs = area / "logs"
    source.mkdir()
    logs.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [source, *library_paths])))
    archive = args.upstream_zip
    if archive is None:
        archive = area / "upstream.zip"
        get_upstream(manifest, archive)
    prefix = manifest["upstream_repository"].split("/")[1] + "-" + manifest["upstream_commit"] + "/"
    paths = {}
    requests = {}
    with ZipFile(archive) as z:
        for mod, item in modules.items():
            rel = Path(*mod.split(".")).with_suffix(".lean")
            if mod in local:
                data = (HERE / "src" / rel).read_bytes()
            else:
                data = z.read(prefix + item["upstream_path"])
            if sha(data) != item["sha256"]:
                raise ValueError(f"Source checksum failed: {mod}")
            if any((p / rel.with_suffix(".olean")).exists() for p in library_paths):
                raise ValueError(f"Project module occurs in a dependency cache: {mod}")
            path = source / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            paths[mod] = rel
            if mod in local:
                requests[mod] = re.findall(r"^#print axioms (\S+)", data.decode("utf8"), re.M)
                if not requests[mod]:
                    raise ValueError(f"No named audit in {mod}")

    def compile_module(mod):
        path = paths[mod]
        out = checked([lean, "-j1", "--root=.", "-o", path.with_suffix(".olean"), path], source, env, 600)
        (logs / (mod + ".log")).write_text(out, encoding="utf8")
        if re.search(r"\b(?:error|warning):", out) or "sorryAx" in out:
            raise ValueError(f"Lean diagnostic in {mod}\n{out}")
        if mod in local:
            verify_audits(out, requests[mod])
        if mod == "Conjecture46Proof" and FINAL + " : BanajiYu.Conjecture46" not in out:
            raise ValueError("Canonical declaration missing")

    dependencies = {name: set(row["imports"]) for name, row in modules.items()}
    sorter = TopologicalSorter(dependencies)
    rank = dict.fromkeys(modules, 1)
    for name in reversed(list(TopologicalSorter(dependencies).static_order())):
        for dep in dependencies[name]:
            rank[dep] = max(rank[dep], 1 + rank[name])
    sorter.prepare()
    ready, active, finished = [], {}, 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while sorter.is_active():
            ready.extend(sorter.get_ready())
            ready.sort(key=lambda m: (-rank[m], m))
            while ready and len(active) < args.jobs:
                name = ready.pop(0)
                active[pool.submit(compile_module, name)] = name
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                name = active.pop(future)
                future.result()
                sorter.done(name)
                finished += 1
                print(f"{finished}/{len(modules)}  {name}", flush=True)

    upstream = source / "CheckEntropy.lean"
    upstream.write_text("import FractalGeometry.Hochman.Main\n" +
                        "".join("#print axioms " + n + "\n" for n in UPSTREAM_AUDITS), encoding="utf8")
    out = checked([lean, "-j1", "--root=.", upstream.name], source, env)
    verify_audits(out, UPSTREAM_AUDITS)
    (logs / "upstream-axioms.log").write_text(out, encoding="utf8")

    statement = HERE / "Statement.lean"
    (source / statement.name).write_bytes(statement.read_bytes())
    out = checked([lean, "-j1", "--root=.", "-DwarningAsError=true", statement.name], source, env)
    final_axioms = verify_audits(out, [FINAL])
    (logs / "statement.log").write_text(out, encoding="utf8")

    checker = lean.with_name("leanchecker" + lean.suffix)
    out = checked([checker, "--verbose", "Conjecture46Proof"], source, env, 900)
    (logs / "kernel.log").write_text(out, encoding="utf8")
    for name, checksum in manifest["controls"].items():
        path = HERE / "controls" / name
        if sha(path.read_bytes()) != checksum:
            raise ValueError(f"Control checksum failed: {name}")
        out = checked([sys.executable, "-X", "utf8", "-B", path], source)
        (logs / (path.stem + ".log")).write_text(out, encoding="utf8")

    audits = sum(map(len, requests.values()))
    if audits != 670:
        raise ValueError(f"Found {audits} local audit requests")
    receipt = {
        "result": "PASS", "lean": version, "mathlib": "065356127b1dc0016f66b7283ce0ce2c4055aa55",
        "manifest_sha256": sha((HERE / "manifest.json").read_bytes()),
        "verifier_sha256": sha(Path(__file__).read_bytes()), "statement_sha256": sha(statement.read_bytes()),
        "upstream_commit": manifest["upstream_commit"], "local_modules": len(local),
        "local_named_audits": audits, "upstream_modules": len(modules) - len(local),
        "upstream_named_audits": UPSTREAM_AUDITS, "theorem": FINAL,
        "final_axioms": final_axioms, "expanded_type": "PASS", "leanchecker": "PASS",
        "finite_controls": sorted(manifest["controls"]),
    }
    (area / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
    print(json.dumps(receipt, indent=2), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cache", type=Path, default=HERE, help="Lake project with the pinned package cache")
    ap.add_argument("--lean", type=Path, help="pinned Lean executable")
    ap.add_argument("--upstream-zip", type=Path, help="offline copy of the pinned upstream sources")
    ap.add_argument("--output", type=Path, help="new directory for compiled files, logs and receipt")
    ap.add_argument("--jobs", type=int, default=2, help="maximum simultaneous compiler processes")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    if args.output:
        out = args.output.resolve()
        out.mkdir(parents=True, exist_ok=False)
        context = nullcontext(out)
    else:
        context = TemporaryDirectory(prefix="banaji-yu-")
    with context as directory:
        build(Path(directory), args)


if __name__ == "__main__":
    main()

