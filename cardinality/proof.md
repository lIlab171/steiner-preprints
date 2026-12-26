# Guide to the proofs

[Statements and notation](README.md) · [How to replay the proofs](verification.md)

This guide gives the argument behind the [formal theorems](lean/NP/Cardinality.lean). It uses the queue construction and the sorted spanning tree bound from [Steiner trees of regular simplices and a counterexample at fixed cardinality, Theorems 3.1 and 6.1](https://github.com/lIlab171/steiner-preprints/blob/v1.0.0/Bardamov-Regular-simplices.pdf). The corresponding Lean proofs are included here.

## 1. A lower bound from edge lengths

Start with a queue of $k$ single leaves. While it contains more than two trees, join the first two at a new root and place the result at the back. Join the last two roots by an edge. In the resulting tree let $h(i,j)$ be the number of edges between leaves $i$ and $j$. Set $K_{ii}=1$ and $K_{ij}=-2^{1-h(i,j)}$ for $i\ne j$. The scalar $E_k$ is the trace of the positive semidefinite square root of $K/2$. See [`ST.E`](lean/ST/Minimum.lean).

Let $0=a_0<a_1\le\cdots\le a_{n-1}$ list the edge lengths of a minimum spanning tree with an initial zero. [`ST.sorted_mst`](lean/ST/Sorted.lean) gives the bound in the first line. The second line follows by summing the increments.

```math
\begin{aligned}
 S(P)&\ge\sum_{j=1}^{n-1}(a_j-a_{j-1})E_{n+1-j},\\
 M(P)&=\sum_{j=1}^{n-1}(a_j-a_{j-1})(n-j).
\end{aligned}
```

Suppose $E_k\ge c(k-1)$ for $2\le k<n$. Keeping the first term gives [`NP.first_layer`](lean/NP/Layers.lean),

```math
 S(P)-cM(P)\ \ge\ a_1\bigl(E_n-c(n-1)\bigr).
```

Here $a_1$ is the minimum distance between distinct terminals. Its positivity is what gives strictness at 513.

## 2. Records and equality

Take $m=2^j$ with $j\ge1$ or $m=3\cdot 2^j$ with $j\ge0$. Let $c=E_m/(m-1)$. The [chord estimate](lean/NP/Chord.lean) and [`NP.record`](lean/NP/Record.lean) show $E_k>c(k-1)$ for every $2\le k<m$. The preceding bound gives $S\ge cM$ at size $m$. A unit regular simplex attains this value by the [simplex calculation](lean/NP/Simplex.lean).

Equality forces every spanning tree increment after the first to vanish. Thus $M=(m-1)a_1$. If any pair of terminals is farther apart than $a_1$, [`NP.strict_separated`](lean/NP/Separation.lean) gives $S>a_1 E_m=cM$. Hence all pairwise distances agree. The same record inequalities for smaller sizes give [`NP.strict_before`](lean/NP/Plateau.lean).

## 3. Equal infima without a minimizer

Let $m\ge512$ belong to either family. Assume $t\ge1$ and $480^2t^3\le(m-1)^2$. For every $1\le s\le t$, [`NP.window_bump`](lean/NP/Gain.lean) yields $E_{m+s}>c(m+s-1)$. The bound in Section 1 is then strict at $n=m+t$. Conversely, [`NP.next_le`](lean/NP/Infimum.lean) shows that adjoining a distinct terminal arbitrarily close to an existing one gives $r_{k+1}\le r_k$. Together these imply $r_{m+t}=r_m$ without attainment at $m+t$.

Normalize by $M=1$, translate one labelled point to the origin and realize the normalized distances in $\mathbb R^{m+t-1}$. Distances from the origin are at most one. Passing to a subsequence and using [continuity](lean/NP/Continuity.lean), the limiting support has the optimal ratio. Fewer than $m$ points are excluded by the strict record. More than $m$ are excluded by the preceding strict bound. Thus the support is a regular simplex with side $1/(m-1)$. The argument allows the original ambient dimension to vary. See [`NP.varying_limit`](lean/NP/Profile.lean).

Taking $m=512$ and $t=1$ works because $480^2\le511^2$. The [counting argument](lean/NP/Limits.lean) gives exactly one double label. Substituting $\sqrt{2/512}=1/16$ gives the value in [`NP.exactRatio`](lean/NP/Main.lean).

## 4. The dimension threshold

For any $n\ge2$ put $k=k(n)$. By normalization and compactness, a sequence approaching $r_{k,k-1}=r_k$ has a limit supported on at most $k$ points. Fewer points would violate the definition of $k$. Thus a minimizer exists at size $k$. Adding nearby terminals proves sufficiency of $d\ge k-1$. See [`NP.first_attained` and `NP.sufficient_dim`](lean/NP/First.lean).

For necessity, suppose $r_{n,d}=r_n$. Compactness in fixed dimension gives an optimal support of size at most $n$. Choose one of smallest size in this dimension. It has at least $k$ points. For a finite set $P$ define $\beta(x,y)$ to be the least possible largest step in a chain in $P$ from $x$ to $y$. This ultrametric is bounded above by the original distance. Its [Euclidean realization](lean/NP/Realization.lean) preserves the minimum spanning length and cannot increase the network length. The rigidity argument for a [minimal support](lean/NP/Rigid.lean) forces the original distances to equal $\beta$. Such a support is affinely independent, so it has at most $d+1$ points. This proves [`NP.threshold`](lean/NP/Threshold.lean).

The same contraction for arbitrary $P$ proves [`NP.ultra_glb`](lean/NP/Restriction.lean). For a quantitative version write $U$ for the Euclidean realization of $\beta$. [`NP.quantitative`](lean/NP/Cardinality.lean) bounds the decrease using weights from an optimal network,

```math
 S(P)^2-r_n^2M(P)^2\ \ge\ S(P)^2-S(U)^2
 \ \ge\ \frac12\sum_{i,j\in P} w_{ij}
       \left(\|i-j\|^2-\beta(i,j)^2\right)\ \ge\ 0.
```

The sum runs over ordered pairs. See [the definition of the weights](lean/NP/Loss.lean) and [the network energy argument](lean/NP/Circuit.lean).

## 5. Asymptotic estimates

The [lower estimate](lean/NP/AsymLower.lean) uses the preceding power of two. The [upper estimate](lean/NP/AsymUpper.lean) rounds to a multiple of a dyadic group size. The two estimates give $\lvert r_n-C-C/n\rvert\le 12n^{-4/3}$ for $n\ge512$. The [sharpness argument](lean/NP/Sharp.lean) uses intervals of equal values to show that the normalized error stays bounded away from zero along a subsequence. See [`NP.order_upper` and `NP.order_sharp`](lean/NP/Asymptotics.lean).

[`NP.duration_iff`](lean/NP/Duration.lean) identifies the largest $t\ge0$ for which $r_{m+t}=r_m$. [`NP.duration_order`](lean/NP/Asymptotics.lean) gives its order along both families. The consequences for $n-1-d_{\min}(n)$ are in [Savings](lean/NP/Savings.lean) and [DimLimit](lean/NP/DimLimit.lean).
