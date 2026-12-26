# The Euclidean Steiner ratio at fixed cardinality

**Ilia Bardamov** · Research note with Lean 4 proofs

We minimize the Steiner ratio over all sets of exactly $n$ distinct points, allowing any finite Euclidean dimension. For $n=2^j$ or $n=3\cdot 2^j$ with $n\ge 2$, the unique minimizer up to similarity is a regular simplex. Along both families the optimal value stays constant for a further $\Theta(n^{2/3})$ points. For general $n$ we give the first correction to the limiting constant, prove the sharp order of the error and determine the least dimension preserving the infimum.

[Research note (PDF)](https://github.com/lIlab171/steiner-preprints/releases/download/cardinality-v1.0.0/Bardamov-Steiner-cardinality.pdf) · [General theorems](lean/NP/Cardinality.lean) · [512 and 513](lean/NP/Main.lean) · [Proof guide](proof.md) · [Reproduction](verification.md)

## The problem

Let $P$ be a set of $n\ge 2$ distinct points in $\mathbb R^d$, with $d\ge 1$. Write $M(P)$ for the length of a minimum spanning tree on $P$. Write $S(P)$ for the infimum of the lengths of finite networks connecting $P$, allowing extra vertices. Define

```math
r_{n,d}=\inf_{\substack{P\subset\mathbb R^d\\ |P|=n}}\frac{S(P)}{M(P)},
\qquad r_n=\inf_{d\ge 1}r_{n,d},
\qquad C=\frac{\sqrt 3}{4-\sqrt 2}.
```

Lean uses finite sets, so repeated labels cannot increase the cardinality. See the definitions of [network costs](lean/CG/Spec.lean), [the unrestricted infimum](lean/NP/Infimum.lean) and [the fixed-dimensional infimum](lean/NP/Fixed.lean).

In [Conjecture 2](https://doi.org/10.20382/jocg.v16i1a1), Fleischmann et al. ask whether a regular simplex always minimizes the ratio at fixed cardinality. The [earlier simplex paper](https://github.com/lIlab171/steiner-preprints/blob/v1.0.0/Bardamov-Regular-simplices.pdf) computes the length for two families of regular simplices and gives counterexamples to the general conjecture. Here we optimize over all point configurations.

The [dimension-independent bound](https://hexagonmath.org/2612.08162v1) and [Eriksson, Theorem 1](https://airr.science/papers/ARR-2026-535Q6TCG2V8ECV34/versions/v1/) give the same infimum $C$ when the number of points can also vary.

## Two families of exact values

**PROVEN** · [`NP.cardinality`](lean/NP/Cardinality.lean) and [`NP.min_iff`](lean/NP/Simplex.lean)

For integers $j$ in the ranges below,

```math
\begin{aligned}
r_m&=\frac{Cm-(2C-1)\sqrt{2/m}}{m-1}
&&\text{if }m=2^j,\quad j\ge 1,\\
r_m&=\frac{Cm-(3C-\sqrt 3)\sqrt{3/m}}{m-1}
&&\text{if }m=3\cdot 2^j,\quad j\ge 0.
\end{aligned}
```

For either family the minimizers are exactly the sets with all pairwise distances equal. Each such $m$ is a strict record, meaning $r_k>r_m$ for $2\le k<m$.

Let $m$ belong to either family, with $m\ge512$. If the integer $t\ge1$ satisfies

```math
480^2t^3\le(m-1)^2,
```

then $r_{m+t}=r_m$ and no configuration of $m+t$ distinct points attains this value. A normalized minimizing sequence has a subsequence whose limiting support is a regular simplex on $m$ vertices. The displayed condition is sufficient. The longest interval starting at $m$ on which the value is constant has length of order $m^{2/3}$ along these families.

For arbitrary $n$ the [asymptotic estimate](lean/NP/Asymptotics.lean) is

```math
r_n=C+\frac{C}{n}+O(n^{-4/3}).
```

The remainder is not $o(n^{-4/3})$ as $n\to\infty$.

## How much dimension is necessary?

**PROVEN** · [`NP.dimension`](lean/NP/Cardinality.lean)

Let $k(n)$ be the first integer $k\ge 2$ with $r_k=r_n$. For every $n\ge 2$ and $d\ge 1$,

```math
\boxed{r_{n,d}=r_n\quad\Longleftrightarrow\quad d\ge k(n)-1.}
```

At cardinality $k(n)$ the infimum is attained. Every minimizer at that cardinality is affinely independent and has ultrametric distances. Thus any three of its points satisfy $|x-z|\le\max\{|x-y|,|y-z|\}$. For general $n$, restricting the search to Euclidean point sets with ultrametric distances leaves $r_n$ unchanged when dimension is free.

Writing $d_{\min}(n)=k(n)-1$, the saving $n-1-d_{\min}(n)$ is $O(n^{2/3})$. In particular $d_{\min}(n)/n\to1$. The threshold concerns equality of infima. Attainment at cardinality $n$ is a separate question, as 513 illustrates.

## What changes at 513?

**PROVEN** · [`NP.exactRatio`](lean/NP/Main.lean)

```math
\boxed{\displaystyle r_{512}=r_{513}
      =\frac{512C-(2C-1)/16}{511}.}
```

| Number of terminals | Configurations attaining the infimum | Least $d$ with $r_{n,d}=r_n$ |
| --- | --- | --- |
| 512 | Exactly the regular simplices, up to similarity | 511 |
| 513 | None | 511 |

Consider any minimizing sequence of 513 labelled points. Normalize each configuration by setting $M=1$ and placing one fixed label at the origin. After realizing these normalized distances in $\mathbb R^{512}$, a subsequence converges to a regular simplex of side $1/511$ with precisely one vertex carrying two labels. The two labels coincide only in the limit. See [`NP.varying_limit`](lean/NP/Profile.lean) and [`NP.cardinality`](lean/NP/Cardinality.lean).

The [earlier simplex paper, Theorem 1.2](https://github.com/lIlab171/steiner-preprints/blob/v1.0.0/Bardamov-Regular-simplices.pdf) gives a configuration of 513 points that improves on the regular simplex of that size. Here the optimization ranges over all configurations of the prescribed size and all finite Euclidean dimensions.

**OPEN** · These results leave the exact values for arbitrary cardinalities and a full classification of the strict records undetermined.

## Scope of verification

OpenAI Codex contributed to developing the proofs, wrote the Lean formalization and verification scripts, and prepared this note. The verification applies to the formal statements linked above. The explanatory text has no separate formal check. No claim of personal proof review, independent peer review or priority is made.
