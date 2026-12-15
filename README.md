# Two preprints on Euclidean Steiner trees

Ilia Bardamov

[Download both preprints](https://github.com/lIlab171/steiner-preprints/releases/download/v1.0.0/Steiner-preprints-v1.zip) · [Lean 4 proof archives](https://github.com/lIlab171/steiner-preprints/releases/tag/lean-v1.0.0)

## [The sharp dimension-independent Euclidean Steiner ratio](Bardamov-Steiner-ratio.pdf)

**PROVEN.** Let S be the minimum length of a network connecting a finite set of at least two points, with extra vertices allowed. Let M be the length of a minimum spanning tree on those points. Over all finite cardinalities and all Euclidean dimensions, the infimum of S/M is √3/(4 − √2). Every finite configuration has a strictly larger ratio.

## [Steiner trees of regular simplices and a counterexample at fixed cardinality](Bardamov-Regular-simplices.pdf)

**PROVEN.** The paper determines the minimum network length for a regular simplex on 2^m or 3·2^m vertices, for integers m ≥ 0 giving at least two vertices. It proves the first part of Conjecture 5 of [Fleischmann et al. (2025)](https://jocg.org/index.php/jocg/article/download/4741/3733/16385#page=4).

**REFUTED.** Conjecture 2 of the same paper fails for infinitely many cardinalities. One example has 513 affinely independent points in dimension 512.

**OPEN.** The sharp bound for arbitrary finite point sets in three dimensions remains outside these results.

## Lean 4 formalizations

| Preprint | Source archive | SHA-256 | Main declarations |
| --- | --- | --- | --- |
| Dimension-independent ratio | [ChungGilbert](https://github.com/lIlab171/steiner-preprints/releases/download/lean-v1.0.0/ChungGilbert-Lean-4.19.0.zip) | [Checksum](https://github.com/lIlab171/steiner-preprints/releases/download/lean-v1.0.0/ChungGilbert-Lean-4.19.0.zip.sha256) | `CG.lower`, `CG.strong`, `CG.sharp`, `CG.exact` |
| Regular simplices | [SteinerSimplex](https://github.com/lIlab171/steiner-preprints/releases/download/lean-v1.0.0/SteinerSimplex-1.0.0-Lean-4.19.0.zip) | [Checksum](https://github.com/lIlab171/steiner-preprints/releases/download/lean-v1.0.0/SteinerSimplex-1.0.0-Lean-4.19.0.zip.sha256) | `ST.dyadic`, `ST.triple`, `ST.counterexamples`, `ST.example513` |

Each archive includes the proof sources, a proof map, pinned dependency versions, a README and a verification script. The simplex archive includes the shared CG library. Either archive can be checked separately.

Download a ZIP and its checksum into the same directory. Run `shasum -a 256 -c <filename>.zip.sha256` with the corresponding file name. Extract the ZIP and follow the enclosed README to prepare Lean 4.19.0 and mathlib v4.19.0. Run `bash verify.sh` from the extracted project directory. A successful run ends with `VERIFIED` and exits with status zero.

## Verification and disclosure

OpenAI Codex contributed to the discovery and development of the proofs, wrote the Lean formalizations and verification scripts, and prepared the text and figures. The papers describe the use of AI. The main formal statements were checked in Lean 4.19.0 with mathlib v4.19.0. The checks cover the formal statements. Independent peer review and priority remain separate questions.

Both source archives match the SHA-256 digests printed in the respective manuscripts. The [original preprint release](https://github.com/lIlab171/steiner-preprints/releases/tag/v1.0.0) contains the two papers, the original README and checksums.

For the planar problem, see [The Steiner ratio of the Euclidean plane, arXiv:2612.20640v1](https://arxiv.org/abs/2612.20640v1).
