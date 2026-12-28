# Real tensor approximation and rank bounds from all flattenings

Two independent papers share a [Lean library](FlatteningBorderRank.lean), a [proof guide](FORMALIZATION.md) and [declaration checks](checks/Verify.lean).

| Paper | Files |
|---|---|
| Extremal Interpolation Nodes and Symmetry in Coefficient-Constrained Real Approximation of a Complex Rank-Two Tensor Family | [PDF](paper/main.pdf) · [TeX](paper/main.tex) |
| Tensor Rank from All Flattenings and a Quadratic Border Rank Lower Bound for Qubits | [PDF](paper/flattenings.pdf) · [TeX](paper/flattenings.tex) |

Use [v1.0.0](https://github.com/ixixi/flattening-border-rank/tree/v1.0.0) for the matching papers, proof guide and Lean library. [Commit 4bc465c](https://github.com/ixixi/flattening-border-rank/tree/4bc465ca1108f8208f0ffa36f773b26e285945c8) pins the Lean sources, dependency versions and checks. Its papers and proof guide are from the preceding version.

How many real products are needed to approximate the real part of a single complex product? For the family below the answer comes from a binomial tail. For instance, at order 100 and nonzero amplitude, the least number of terms for a relative Frobenius error of at most 10% is [62](FlatteningBorderRank/Algebra/RealCases.lean).

## Real approximation at every budget

Let $d\ge1$, $c\in\mathbb C$ and $T_d(c)=\mathrm{Re}(c(e_0+\mathrm i e_1)^{\otimes d})$. With at most $k$ real products, the infimum of squared Frobenius error is

$$
\lvert c\rvert^2\sum_{j=k}^{d-1}\binom{d-1}{j}.
$$

The empty sum is zero. The infimum is a minimum in the closure. Under the ordinary rank constraint it is attained exactly for $k=0$, $k=1$, $k\ge d$ or $c=0$.

For $c\ne0$ both real ranks are $d$. Both complex ranks are two when $d\ge2$. For $1\le k<d$ the nearest tensors in the real closure form a $(d-1)$-torus with exactly $d$ symmetric members. The symmetric members are also the closest binary forms with a real root of multiplicity at least $d-k+1$ in the Bombieri–Weyl metric.

| Result | Source | Lean declarations in `FlatteningBorderRank.RealExample` |
|---|---|---|
| Minimum, infimum and ordinary attainment | [RealOptimal](FlatteningBorderRank/Algebra/RealOptimal.lean) | `optimal_minimum`, `optimal_glb`, `optimal_attained_iff` |
| All nearest tensors | [RealMinimizers](FlatteningBorderRank/Algebra/RealMinimizers.lean) | `nearest_iff`, `trunc_eq_iff` |
| Topology and symmetric members | [RealTorus](FlatteningBorderRank/Algebra/RealTorus.lean) | `torus`, `symmetric_nearest_card`, `Nearest.signed_powers` |
| Bounded coefficients | [RealLimits](FlatteningBorderRank/Algebra/RealLimits.lean) | `bounded_weight_gap`, `weights_escape` |
| Relative error and feasibility | [RealRelative](FlatteningBorderRank/Algebra/RealRelative.lean) | `weight_tail`, `relative_glb`, `feasible_iff` |
| Exact halfway threshold | [RealHalf](FlatteningBorderRank/Algebra/RealHalf.lean) | `half_iff` |
| Fixed accuracy | [RealConcentration](FlatteningBorderRank/Algebra/RealConcentration.lean) | `leastTerms_bounds`, `leastTerms_asymptotic` |

For nonzero amplitude, the squared relative infimum is the probability that a fair binomial variable with $d-1$ trials is at least $k$. It is at least one half exactly when $2k\le d$. For fixed relative tolerance $0<\varepsilon<1$, the least number of real products is $d/2+O_\varepsilon(\sqrt d)$.

## How large must the coefficients be?

Fix $d$, $c\ne0$ and $2\le k<d$. Write each summand as a signed real coefficient times a product of unit vectors. Along **every** minimizing sequence, even the smallest absolute coefficient tends to infinity.

Cap each absolute coefficient at $A\lvert c\rvert$. Define the excess by dividing the squared error by $\lvert c\rvert^2$ and subtracting the binomial sum above. Let $G(A)$ be the minimum excess over sums of $k$ products, and $G^{\rm sym}(A)$ the minimum for $k$ signed symmetric powers. The normalized minima are [independent of the nonzero amplitude](FlatteningBorderRank/Algebra/CapUniform.lean) at every $A\ge0$.

**For all sufficiently large finite caps, imposing symmetry costs nothing.** Set $t=A^{-1/(k-1)}$. For fixed $d,k$ there is a function $F$ analytic at zero with

$$
G(A)=G^{\rm sym}(A)=F(t^2)=\binom d{k+1}V_k t^2+B_{d,k}t^4+O_{d,k}(t^6).
$$

The threshold and the remainder bound work for every nonzero $c$. The proof gives no numerical threshold. The [fourth-order coefficient](FlatteningBorderRank/Algebra/CapCoefficients.lean) can have either sign. It is $1/4$ for $(d,k)=(3,2)$ and $-168$ for $(8,2)$.

At these caps the minimizing tensors form a $(d-1)$-torus with exactly $d$ symmetric members. Each minimizing tensor has a unique feasible representation with $k$ terms up to permutations and compensated signs. After ordering by the common nodes, both coefficients attain the cap for $k=2$. For $k\ge3$ exactly the $k-2$ interior terms do.

### An extremal problem for interpolation nodes

The constant $V_k$ is the least sum of squares of $k$ centered real nodes with $\prod_{j\ne i}\lvert y_i-y_j\rvert\ge 1$ at each node. Equivalently, take any $k$ real numbers with $\sum_i x_i^2=1$ and form $\omega(X)=\prod_i(X-x_i)$. The largest possible value of $\min_i\lvert\omega'(x_i)\rvert$ is $(\sqrt{V_k})^{1-k}$. Its maximizers are the optimal nodes divided by $\sqrt{V_k}$, up to permutation.

As $A\to\infty$, consider sums respecting the cap with excess divided by $G(A)$ tending to one. After relabeling the terms at each step, the absolute coefficients divided by $A\lvert c\rvert$ have the following limits.

| Terms | Optimal nodes | Two endpoints | Interior |
|---|---|---|---|
| $k=2$ | $-1/2$ and $1/2$ | $1$ | None |
| Odd $k\ge3$ | Scaled Chebyshev extrema | $1/2$ | $1$ |
| Even $k\ge4$ | Endpoints and roots of a reflected Jacobi pair, scaled together | $a_{k-1}$ | $1$ |

For odd $n=k-1\ge3$, an integral balance determines $0<a_n<1/2$. Along odd $n$ we have $n^3(1/2-a_n)\to 8/\pi^2$.

For example, with $k=11$ the **least** cap required to halve a small allowed excess grows by a factor tending to 32. This limit concerns fixed $d>11$.

| Result | Lean file and principal declarations in `FlatteningBorderRank.RealExample` |
|---|---|
| Optimal nodes on the sphere | [NodeExtremal](FlatteningBorderRank/Algebra/NodeExtremal.lean) · `leastNodeDerivative_max` |
| Alignment and exact equality | [CapSymmetry](FlatteningBorderRank/Algebra/CapSymmetry.lean) · `capProfile`, `gap_eq_symGap` |
| Optimal decompositions and tensor orbits | [CapClassification](FlatteningBorderRank/Algebra/CapClassification.lean) · `capClassification` |
| Analytic coordinates and active terms | [CapMain](FlatteningBorderRank/Algebra/CapMain.lean) · `gap_profiles`, `gap_saturation` |
| Expansion with uniform error | [CapMain](FlatteningBorderRank/Algebra/CapMain.lean) · `gap_analytic`, `gap_sixth`, [CapExamples](FlatteningBorderRank/Algebra/CapExamples.lean) · `capB_examples` |
| Binary forms and the chosen multiple root | [Bombieri](FlatteningBorderRank/Algebra/Bombieri.lean) · `bombieri_minimum`, `bombieri_root_order` |
| Quantitative bound on every coefficient | [GapWeights](FlatteningBorderRank/Algebra/GapWeights.lean) · `individual_weight_lower`, `all_weights_escape` |
| Leading constant for both constraints | [GapLimit](FlatteningBorderRank/Algebra/GapLimit.lean) · `gap_limit`, `symGap_limit` |
| Two-sided fourth-order remainder | [GapTwoSided](FlatteningBorderRank/Algebra/GapTwoSided.lean) · `gap_two_sided_rate`, `gap_scaled_rate` |
| Even nodes and limiting weights | [GapEven](FlatteningBorderRank/Algebra/GapEven.lean) · `optNodes_even`, `V_even`, `gap_weight_ratios_even` |
| Endpoint asymptotic | [JacobiLimit](FlatteningBorderRank/Algebra/JacobiLimit.lean) · `jacA_asymptotic` |
| Optimal nodes | [GapNodes](FlatteningBorderRank/Algebra/GapNodes.lean) · `optNodes_unique`, [GapOdd](FlatteningBorderRank/Algebra/GapOdd.lean) · `optNodes_odd`, `V_odd` |
| Absolute coefficients under asymptotic optimality | [GapRatios](FlatteningBorderRank/Algebra/GapRatios.lean) · `gap_weight_ratios`, `gap_weight_ratios_odd` |
| Inverse asymptotics and limiting ratios | [GapBudget](FlatteningBorderRank/Algebra/GapBudget.lean) · `gap_leastCap`, `gap_halving`, [GapValues](FlatteningBorderRank/Algebra/GapValues.lean) · `gap_halving_values` |

## Bounds from all flattenings

Let $X$ be a real or complex tensor of order $d\ge1$. Suppose all flattenings have rank at most $r\ge1$ and every single-site flattening has rank at most $\ell\ge1$. One can always take $\ell=r$. Set $K_\ell^*(1)=1$ and write

$$
D(r)=\binom{2r-2}{r-1},\qquad K_\ell^*(r)=\ell^{2r-3}D(r)\quad(r\ge2).
$$

The [main bounds](FlatteningBorderRank/Refinement.lean) give complex border rank at most $K_\ell^{\ast}(r)$, complexifying real input, and ordinary rank at most $\min\lbrace \ell^{d-1},d K_\ell^{\ast}(r)\rbrace$ over the original field. For fixed local support cap $\ell$, the border bound is at most $(4\ell^2)^{r-1}$. For $r,\ell\ge2$, put $t=\min\lbrace d,2r-2\rbrace$. The ordinary rank is also at most

$$
(d-t+1)\ell^{t-1}D(r).
$$

In Lean, `local_complex` and `local_real` use the singleton ranks. The unrestricted specializations are `sharp_complex` and `sharp_real`. See `support_rank`, `order_complex` and `order_real` for the other ordinary bounds. See the [comparison with Cala](FlatteningBorderRank/Comparison.lean) and the exponents for He in [LocalLower](FlatteningBorderRank/LocalLower.lean).

**A lower bound already holds on qubits.** For $r\ge3$ there are tensors on $r-2$ binary factors with entries in the nonnegative integers supported on strings of weight at most three, all flattening ranks at most $r$, and complex border rank at least

$$
\left\lceil \frac{r^2-5r+12}{6} \right\rceil.
$$

On each cut, rows and columns of weight at most one cover the allowed entries. A dimension count on this support gives the lower bound. Thus every fixed $\ell\ge2$ requires at least quadratic growth in $r$. Whether exponential growth is necessary remains open here.

- [LocalLower](FlatteningBorderRank/LocalLower.lean) proves `LocalLower.binary`, `LocalLower.quadratic` and `LocalLower.universal_bound`. For five qubits `LocalLower.five_qubits` gives a lower bound of six at $r=4$.
- The [complex W tensor](FlatteningBorderRank/WExample.lean) has border rank two and ordinary rank $d$ for $d\ge2$.
- [Three-axis examples](FlatteningBorderRank/Lower.lean) give a necessary bound of at least $r^3/(3r-2)$. At $r=3$, the [alternating tensor](FlatteningBorderRank/Alternating.lean) has complex border rank at least five.
- The [approximation corollary](FlatteningBorderRank/Approximation.lean#L164) starts from a common approximant supplied by [SimApprox v1.1.0](https://github.com/ixixi/simultaneous-flattening-approximation/tree/v1.1.0). A [product of local maps](FlatteningBorderRank/Approximation.lean#L81) moves it into the input’s local supports without increasing the error or any cut rank. The resulting tensor satisfies the rank bounds for any singleton cap on either the input or the resulting tensor.

## Build and check

The project uses [Lean 4.37.1](lean-toolchain) and the dependency revisions in [lake-manifest.json](lake-manifest.json). Run these commands from the repository root with Lean and Lake available. The first command downloads cached mathlib artifacts.

```sh
lake exe cache get
lake build FlatteningBorderRank +SimApprox.Hilbert +SimApprox.Obstruction
lake env lean -DautoImplicit=false -DwarningAsError=true checks/Verify.lean
```

The checks cover all 1,455 explicitly named library declarations, including private lemmas and all three named instances, and 39 selected SimApprox declarations. Generated constructors, projections and anonymous examples have no separate checks. The final listing gives source locations from the compiled Lean modules.

For each declaration, Lean prints the type (`#check`), a formatted view of the body or structure (`#print`), and its transitive axiom dependencies (`#print axioms`). The formatted output can abbreviate subterms with `⋯`. Follow the links in the [proof guide](FORMALIZATION.md) to read the source. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

The four [target propositions](FlatteningBorderRank/Targets.lean) are proved in [Main.lean](FlatteningBorderRank/Main.lean). Import `FlatteningBorderRank.Refinement` for the stronger bounds in the paper. The Lean dependency stays at SimApprox v1.1.0. The revised [v1.1.1 paper](https://github.com/ixixi/simultaneous-flattening-approximation/tree/v1.1.1) uses the same Lean sources.

The papers can be typeset separately with pdfLaTeX and TikZ. Each source contains its own figures and bibliography. The loop builds both papers.

```sh
cd paper
for paper in main flattenings; do
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$paper.tex" || exit 1
  done
done
```
