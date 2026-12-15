# Two preprints on Euclidean Steiner trees

Ilia Bardamov

## [The sharp dimension-independent Euclidean Steiner ratio](Bardamov-Steiner-ratio.pdf)

**PROVEN.** Let S be the minimum length of a network connecting a finite set of at least two points, with extra vertices allowed. Let M be the length of a minimum spanning tree on those points. Over all finite cardinalities and all Euclidean dimensions, the infimum of S/M is √3/(4 − √2). Every finite configuration has a strictly larger ratio.

## [Steiner trees of regular simplices and a counterexample at fixed cardinality](Bardamov-Regular-simplices.pdf)

**PROVEN.** The paper determines the minimum network length for a regular simplex on 2^m or 3·2^m vertices, for integers m ≥ 0 giving at least two vertices. It proves the first part of Conjecture 5 of [Fleischmann et al. (2025)](https://jocg.org/index.php/jocg/article/download/4741/3733/16385#page=4).

**REFUTED.** Conjecture 2 of the same paper fails for infinitely many cardinalities. One example has 513 affinely independent points in dimension 512.

**OPEN.** The sharp bound for arbitrary finite point sets in three dimensions remains outside these results.

## Verification and disclosure

OpenAI Codex contributed to the discovery and development of the proofs, wrote the Lean formalizations and verification scripts, and prepared the text and figures. The papers describe the use of AI. The main formal statements were checked in Lean 4.19.0 with mathlib v4.19.0. The checks cover the formal statements. Independent peer review and priority remain separate questions.

The two manuscripts identify the corresponding Lean archives by file name and SHA-256 digest. This package contains the two PDF preprints, this guide and a SHA-256 manifest. The formalization archives are separate.

For the planar problem, see [The Steiner ratio of the Euclidean plane, arXiv:2612.20640v1](https://arxiv.org/abs/2612.20640v1).
