# Verifying the fixed-cardinality results

[Research note](README.md) · [Proof guide](proof.md) · [Recorded run](replay.txt)

## Statements to inspect

Start with the definitions of [the two lengths](lean/CG/Spec.lean), [`rn`](lean/NP/Infimum.lean) and [`rnd`](lean/NP/Fixed.lean). Each row below links to a proposition and a proof of that proposition.

| Theorem | Proposition | Content |
| --- | --- | --- |
| [`NP.exactRatio`](lean/NP/Main.lean) | `NP.Result` | Value, equality cases, nonattainment and dimension thresholds at 512 and 513 |
| [`NP.cardinality`](lean/NP/Cardinality.lean) | `NP.N001` | Two exact families, intervals of constant value, limiting configurations and asymptotics |
| [`NP.dimension`](lean/NP/Cardinality.lean) | `NP.N002` | First occurrence, sharp dimension threshold, ultrametric reduction and dimension savings |
| [`NP.quantitative`](lean/NP/Cardinality.lean) | `NP.N002Loss` | Quantitative loss under contraction to the ultrametric model |

The 98 `CG` and `ST` modules are unchanged from [the Lean archive accompanying the simplex paper](https://github.com/lIlab171/steiner-preprints/releases/download/lean-v1.0.0/SteinerSimplex-1.0.0-Lean-4.19.0.zip). This distribution includes them so the local project sources are complete. The 55 `NP` modules include the entry point `NP.Main`.

## Reproduction

Use Python 3.9 or newer, Git and Lean 4.19.0. The [toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) select Lean 4.19.0 and mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Third-party dependencies and compiled Lean objects are excluded.

Start in this directory, next to `SHA256SUMS`. With Elan installed and network access for the first dependency download, run

```bash
set -eu
shasum -a 256 -c SHA256SUMS
cd lean
lake exe cache get
lake env python3 verify.py
```

On Linux, `sha256sum -c SHA256SUMS` can replace the first check. For a prepared offline installation, start in `lean` with the pinned `lean` binary on `PATH` and `LEAN_PATH` pointing to the compiled mathlib and dependency search directories. Exclude earlier builds of this project. Then run `python3 verify.py`. The [recorded check](replay.txt) used that offline route.

## What is checked?

[verify.py](lean/verify.py) compiles the project from source in dependency order, writing objects to a fresh temporary directory. It then runs [Kernel.lean](lean/Kernel.lean), which loads the compiled declarations, checks the four literal theorem types, and collects the transitive dependencies of all project theorems. It rejects unsafe or partial dependencies and any axiom outside `propext`, `Classical.choice` and `Quot.sound`. Project modules may declare no axioms.

The verifier replays the declarations in a fresh Lean kernel environment and compares types and proof terms. A negative control submits an unrelated proof at the type `NP.Result`. Success requires rejection of the invalid proof. A complete run exits with status zero, reports acceptance of all four theorems, and ends with

```text
Kernel rejected invalid proof (negative control)
Replay complete
```

This is a second check by the Lean kernel. It does not establish that the definitions capture the intended question, that the prose is error-free or that the results are new.
