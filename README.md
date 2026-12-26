# Euclidean Steiner trees and the Steiner ratio

Ilia Bardamov

## [The Euclidean Steiner ratio at fixed cardinality](Bardamov-Steiner-cardinality.pdf)

[Release with Lean 4 proofs](https://github.com/lIlab171/steiner-preprints/releases/tag/cardinality-v1.0.0) · [Results and formulas](cardinality/README.md) · [Proof guide](cardinality/proof.md) · [Verification](cardinality/verification.md)

Let $r_n$ be the infimum of the Steiner ratio over all sets of exactly $n$ distinct points in any finite Euclidean dimension.

**PROVEN.** For $m=2^j$ or $m=3\cdot 2^j$ with $j$ a nonnegative integer and $m\ge 2$, the unique minimizer up to similarity is a regular simplex. Along both families the infimum stays constant for a further $\Theta(m^{2/3})$ cardinalities. For example, $r_{512}=r_{513}$. Only regular simplices attain the value at 512, and no set of 513 distinct points attains it.

**PROVEN.** For general $n$, we have $r_n=C+C/n+O(n^{-4/3})$ with $C=\sqrt{3}/(4-\sqrt{2})$. The error has sharp order. If $k$ is the first index with $r_k=r_n$, the least dimension preserving $r_n$ is $k-1$.

**OPEN.** The exact value for arbitrary $n$ and the complete list of strict decreases of $r_n$ remain undetermined.

## Earlier preprints of 15 December 2026

[Download both earlier preprints](https://github.com/lIlab171/steiner-preprints/releases/download/v1.0.0/Steiner-preprints-v1.zip) · [Lean 4 proof archives](https://github.com/lIlab171/steiner-preprints/releases/tag/lean-v1.0.0)

### [The sharp dimension-independent Euclidean Steiner ratio](Bardamov-Steiner-ratio.pdf)

**PROVEN.** Let S be the minimum length of a network connecting a finite set of at least two points, with extra vertices allowed. Let M be the length of a minimum spanning tree on those points. Over all finite cardinalities and all Euclidean dimensions, the infimum of S/M is √3/(4 − √2). Every finite configuration has a strictly larger ratio. See also [Hexagon 2612.08162v1](https://hexagonmath.org/2612.08162v1).

### [Steiner trees of regular simplices and a counterexample at fixed cardinality](Bardamov-Regular-simplices.pdf)

**PROVEN.** The paper determines the minimum network length for a regular simplex on 2^m or 3·2^m vertices, for integers m ≥ 0 giving at least two vertices. It proves the first part of Conjecture 5 of [Fleischmann et al. (2025)](https://jocg.org/index.php/jocg/article/download/4741/3733/16385#page=4).

**REFUTED.** Conjecture 2 of the same paper fails for infinitely many cardinalities. One example has 513 affinely independent points in dimension 512.

**OPEN.** The sharp bound for arbitrary finite point sets in three dimensions remains outside these results.

## Lean 4 formalizations

| Preprint | Source archive | SHA-256 | Main declarations |
| --- | --- | --- | --- |
| Fixed cardinality | [SteinerCardinality](https://github.com/lIlab171/steiner-preprints/releases/download/cardinality-v1.0.0/SteinerCardinality-Lean-4.19.0.zip) | [Checksum](https://github.com/lIlab171/steiner-preprints/releases/download/cardinality-v1.0.0/SteinerCardinality-Lean-4.19.0.zip.sha256) | `NP.cardinality`, `NP.dimension`, `NP.quantitative`, `NP.exactRatio` |
| Dimension-independent ratio | [ChungGilbert](https://github.com/lIlab171/steiner-preprints/releases/download/lean-v1.0.0/ChungGilbert-Lean-4.19.0.zip) | [Checksum](https://github.com/lIlab171/steiner-preprints/releases/download/lean-v1.0.0/ChungGilbert-Lean-4.19.0.zip.sha256) | `CG.lower`, `CG.strong`, `CG.sharp`, `CG.exact` |
| Regular simplices | [SteinerSimplex](https://github.com/lIlab171/steiner-preprints/releases/download/lean-v1.0.0/SteinerSimplex-1.0.0-Lean-4.19.0.zip) | [Checksum](https://github.com/lIlab171/steiner-preprints/releases/download/lean-v1.0.0/SteinerSimplex-1.0.0-Lean-4.19.0.zip.sha256) | `ST.dyadic`, `ST.triple`, `ST.counterexamples`, `ST.example513` |

Each archive includes the proof sources, a proof map, pinned dependency versions, a README and a verification script. The simplex archive includes the shared CG library. Each archive can be checked separately.

Download a ZIP and its checksum into the same directory. Run `shasum -a 256 -c <filename>.zip.sha256` with the corresponding file name. Extract the ZIP and follow the enclosed README to prepare Lean 4.19.0 and mathlib v4.19.0.

- For fixed cardinality, follow the [verification instructions](cardinality/verification.md). A successful run of `lake env python3 verify.py` from `cardinality/lean` ends with `Replay complete`.
- For the two earlier archives, run `bash verify.sh` from the extracted project directory. A successful run ends with `VERIFIED`.

## Verification and disclosure

OpenAI Codex contributed to the discovery and development of the proofs, wrote the Lean formalizations and verification scripts, and prepared the text and figures. The papers describe the use of AI. The main formal statements were checked in Lean 4.19.0 with mathlib v4.19.0. The checks cover the formal statements. Independent peer review and priority remain separate questions.

All three source archives match the SHA-256 digests printed in the respective manuscripts. The [original preprint release](https://github.com/lIlab171/steiner-preprints/releases/tag/v1.0.0) contains the two papers, the original README and checksums.

For the planar problem, see [The Steiner ratio of the Euclidean plane, arXiv:2612.20640v1](https://arxiv.org/abs/2612.20640v1).
