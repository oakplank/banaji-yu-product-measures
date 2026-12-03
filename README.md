# Absolute continuity of products of self-similar measures

Suppose each of several independent random numbers has a self-similar distribution supported on the positive real line. If their lower correlation dimensions sum to more than one, the product has a density with respect to Lebesgue measure. The factors may use the same distribution. The similarities can reflect, contract by different amounts, or have exact overlaps. This is Banaji and Yu’s Conjecture 4.6. [Original question](https://arxiv.org/html/2503.07508v3#S4.Thmthm6)

**[Read the preprint (PDF)](products-of-measures.pdf)** · [LaTeX source](products-of-measures.tex) · [Expanded theorem](proof/Statement.lean) · [Verification receipt](verification.json)

The proof takes logarithms and studies the sum near each positive input. Within each coordinate it reserves a random swap of two letters. The remaining letters supply the entropy estimate. Large Fourier coefficients from two independent swaps can coincide only on a small fraction of prefixes. The bounds compare successive approximations to the logarithmic output and show that it gives zero mass to sets of zero length. [Final Lean proof](proof/src/Conjecture46Proof.lean)

## Reproduce the theorem

Install Python 3.10 or newer, Git and [elan](https://github.com/leanprover/elan). From the root of a clone, run:

```sh
cd proof
lake exe cache get
python verify.py --output ../verification-build
```

Use `python3` if that is the name of your Python executable. The first command after `cd` obtains the pinned mathlib cache. The verifier fetches the upstream entropy proof by commit and checks each source file against its SHA-256 digest. It compiles all 155 upstream modules and 283 local modules in a new directory. It checks 670 local axiom reports, two upstream reports, the expanded theorem, the final module with `leanchecker`, and both finite control programs. The build writes its logs and `receipt.json` under the output directory. Use a new output path for each run. Pass `--jobs N` to choose the number of simultaneous compiler processes. An existing Lake project at the same package revisions can be supplied with `--cache PATH`.

The reference run began with an empty project directory. After 330 successful modules, one compiler process reached its ten-minute wall limit. The same module passed in 55.1 seconds when run alone. The build retained the 330 verified objects, rechecked their hashes and declaration reports, and continued with two workers. The receipt records the SHA-256 of every compiled object. [Verification receipt](verification.json)

The theorem is `BanajiYu.conjecture46_proved`. Its axioms are `propext`, `Classical.choice` and `Quot.sound`. The lower correlation dimension is the Fourier definition in Banaji and Yu’s equation (2.1). `productLaw` is the pushforward of the independent product measure by multiplication. [Definitions](proof/src/ProductMeasures.lean) · [Source checksums](proof/manifest.json)

The source directory contains the exact bytes compiled with Lean 4.35.0-rc2. The archived verifier applied mathlib API updates to 46 files. The manifest records both hashes for those files. The canonical theorem definition is byte-for-byte identical to its archived source. The paper follows the common-time proof and distinguishes the stopping depth from the number of tail scales tested. [Earlier manuscript](https://github.com/oakplank/mathematics/blob/300188a29eba32203d2598a6ff4955d91f3f4d3e/fractal-geometry/banaji-yu-4-6/products-of-measures.pdf)

To rebuild the PDF, run `tectonic products-of-measures.tex` from the repository root.

## Contributions and licenses

Jacob Branch (@oakplank) directed the research. OpenAI Codex developed the argument, Lean proofs, computations and manuscript under his direction. Independent specialist review is pending. Cite the versioned preprint as **Jacob Branch, “Absolute continuity of products of self-similar measures,” December 2026, v1.0.0**. [Release](https://github.com/oakplank/banaji-yu-product-measures/releases/tag/v1.0.0)

The manuscript and PDF are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The original Lean and Python code is licensed under the [MIT License](LICENSE). Upstream packages retain their own licenses. [Dependencies and credits](THIRD_PARTY.md)

