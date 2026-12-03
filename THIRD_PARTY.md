# Proof dependencies

The project modules in `proof/src` contain the local proof. The verifier fetches the following published Lean sources from the pinned upstream repository. Each file used by the build has a SHA-256 entry in the [manifest](proof/manifest.json).

| Source | Use and attribution |
| --- | --- |
| [FractalGeometry](https://github.com/sascha2718/lean-fractal-geometry/tree/2f3f2589cf364811ba240b2195a583cd2228f870) | Sascha Troscheit’s library supplies the scalar entropy-growth theorem, the Birkhoff input and supporting modules. The project uses the [Apache License 2.0](https://github.com/sascha2718/lean-fractal-geometry/blob/2f3f2589cf364811ba240b2195a583cd2228f870/LICENSE). |
| [AnalyticESC](https://github.com/sascha2718/lean-dual-analytic-ifs/tree/0155d92226966a90fa219bbcb9d44d2ed89d84d2) | The upstream closure includes 16 modules from the formalization of work by Balázs Bárány, István Kolossváry and Sascha Troscheit. [Upstream license](https://github.com/sascha2718/lean-fractal-geometry/blob/2f3f2589cf364811ba240b2195a583cd2228f870/provenance/AnalyticESC/LICENSE). |
| [ExactOverlaps](https://github.com/ckkogler/exact-overlaps-one-dim-lean/tree/99c43adec5c5127ff9a65663641fe51f57c8f7d3) | Samuel Kittle and Constantin Kogler’s development supplies the sufficient inverse entropy theorem. The build uses 129 modules from the upstream vendor directory. Copyright 2026 Constantin Kogler. [BSD Zero Clause license](https://github.com/sascha2718/lean-fractal-geometry/blob/2f3f2589cf364811ba240b2195a583cd2228f870/vendor/LICENSE) and [additional source notice](https://github.com/sascha2718/lean-fractal-geometry/blob/2f3f2589cf364811ba240b2195a583cd2228f870/vendor/LpSelfSimilar-LICENSE). |
| [Lean 4](https://github.com/leanprover/lean4/releases/tag/v4.35.0-rc2) and [mathlib](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) | The compiler, kernel checker, mathematical library and package cache are separate dependencies. [Lean license](https://github.com/leanprover/lean4/blob/v4.35.0-rc2/LICENSE) · [mathlib license](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/LICENSE) · [package revisions](proof/lake-manifest.json). |

Amlan Banaji and Han Yu posed the conjecture. The estimate on entropy growth is due to Michael Hochman. The paper cites the versions and authors used in the argument. [Original conjecture](https://arxiv.org/html/2503.07508v3#S4.Thmthm6) · [Hochman’s theorem](https://doi.org/10.4007/annals.2014.180.2.7)

