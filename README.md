# Real tensor approximation and rank bounds from all flattenings

Two independent papers share a [Lean library](FlatteningBorderRank.lean), a [proof guide](FORMALIZATION.md) and [declaration checks](checks/Verify.lean).

| Paper | Files |
|---|---|
| Real Approximation of a Complex Rank-Two Tensor Family under Rank and Coefficient Constraints | [PDF](paper/main.pdf) · [TeX](paper/main.tex) |
| Improved Tensor Rank and Border Rank Bounds from All Flattenings | [PDF](paper/flattenings.pdf) · [TeX](paper/flattenings.tex) |

How many real products are needed to approximate the real part of a single complex product? For the family below the answer comes from a binomial tail. For instance, at order 100, a relative Frobenius error of at most 10% requires exactly [62 real products](FlatteningBorderRank/Algebra/RealCases.lean).

## Real approximation at every budget

Let $d\ge1$, $c\in\mathbb C$ and $T_d(c)=\operatorname{Re}(c(e_0+\mathrm i e_1)^{\otimes d})$. With at most $k$ real products, the infimum of squared Frobenius error is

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

Fix $c\ne0$ and $2\le k<d$. Write each summand as a signed real coefficient times a product of unit vectors. Along **every** minimizing sequence, even the smallest absolute coefficient tends to infinity.

If each absolute coefficient is at most $A\lvert c\rvert$, let $G(A)$ be the minimum squared error divided by $\lvert c\rvert^2$ minus the optimal binomial sum above. For both unrestricted products and signed symmetric powers,

$$
\lim_{A\to\infty} A^{2/(k-1)}G(A)=\binom d{k+1} V_k.
$$

Here $V_k$ is the minimum sum of squares of $k$ distinct real nodes with sum zero and with $\prod_{j\ne i}\lvert y_i-y_j\rvert\ge 1$ at every node $i$. For odd $k$, the optimal nodes are scaled Chebyshev extrema. In decompositions with excess divided by $G(A)$ tending to one, the absolute coefficients divided by the cap converge, up to permutation, to two halves and $k-2$ ones.

For example, with $k=11$ the **least** cap required to halve a small allowed excess grows by a factor tending to 32. This limit concerns fixed $d>11$.

| Result | Lean file and principal declarations in `FlatteningBorderRank.RealExample` |
|---|---|
| Binary forms and the chosen multiple root | [Bombieri](FlatteningBorderRank/Algebra/Bombieri.lean) · `bombieri_minimum`, `bombieri_root_order` |
| Quantitative bound on every coefficient | [GapWeights](FlatteningBorderRank/Algebra/GapWeights.lean) · `individual_weight_lower`, `all_weights_escape` |
| Leading constant for both constraints | [GapLimit](FlatteningBorderRank/Algebra/GapLimit.lean) · `gap_limit`, `symGap_limit` |
| Optimal nodes | [GapNodes](FlatteningBorderRank/Algebra/GapNodes.lean) · `optNodes_unique`, [GapOdd](FlatteningBorderRank/Algebra/GapOdd.lean) · `optNodes_odd`, `V_odd` |
| Absolute coefficients under asymptotic optimality | [GapRatios](FlatteningBorderRank/Algebra/GapRatios.lean) · `gap_weight_ratios`, `gap_weight_ratios_odd` |
| Inverse asymptotics and limiting ratios | [GapBudget](FlatteningBorderRank/Algebra/GapBudget.lean) · `gap_leastCap`, `gap_halving`, [GapValues](FlatteningBorderRank/Algebra/GapValues.lean) · `gap_halving_values` |

## Bounds from all flattenings

Let $X$ be a real or complex tensor of order $d\ge1$. Suppose every flattening has rank at most $r\ge1$. Set $K(1)=K_2(1)=1$ and for $r\ge2$ write

$$
K(r)=r^{2r-3+\lfloor(r-1)/2\rfloor}\binom{2r-2}{r-1},
\qquad K_2(r)=2^{2r-3}\binom{2r-2}{r-1}.
$$

The [main bounds](FlatteningBorderRank/Main.lean) give complex border rank at most $K(r)$, complexifying real input, and ordinary rank at most $dK(r)$ over the original field. For local dimensions at most two, [both bounds](FlatteningBorderRank/Binary.lean) hold with $K_2(r)\le\min\{K(r),16^{r-1}\}$. The complex border bound is uniform in the order and dimensions. Section 1 of the [flattenings paper](paper/flattenings.pdf) compares earlier estimates. The [numerical comparison](FlatteningBorderRank/Comparison.lean) checks Cala’s formula, both upper bounds and the general lower bounds at caps two through five.

- The [complex W tensor](FlatteningBorderRank/WExample.lean) has border rank two and ordinary rank $d$ for $d\ge2$.
- [Three-axis examples](FlatteningBorderRank/Lower.lean) give a necessary bound of at least $r^3/(3r-2)$. At $r=3$, the [alternating tensor](FlatteningBorderRank/Alternating.lean) has complex border rank at least five.
- The [approximation corollary](FlatteningBorderRank/Approximation.lean) applies the bounds to the same common approximant supplied by [SimApprox v1.1.0](https://github.com/ixixi/simultaneous-flattening-approximation/tree/v1.1.0).

## Build and check

The project uses [Lean 4.37.1](lean-toolchain) and the dependency revisions in [lake-manifest.json](lake-manifest.json). Run these commands from the repository root with Lean and Lake available. The first command downloads cached mathlib artifacts.

```sh
lake exe cache get
lake build FlatteningBorderRank +SimApprox.Hilbert +SimApprox.Obstruction
lake env lean -DautoImplicit=false -DwarningAsError=true checks/Verify.lean
```

The checks cover all 732 explicitly named library declarations, including private lemmas and both named instances, and 35 selected SimApprox declarations. Generated constructors, projections and anonymous examples have no separate checks. The final listing gives source locations from the compiled Lean modules.

For each declaration, Lean prints the type (`#check`), a formatted view of the body or structure (`#print`), and its transitive axiom dependencies (`#print axioms`). The formatted output can abbreviate subterms with `⋯`. Follow the links in the [proof guide](FORMALIZATION.md) to read the source. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

The four [target propositions](FlatteningBorderRank/Targets.lean) are proved in [Main.lean](FlatteningBorderRank/Main.lean). The general bounds can be imported on their own with `import FlatteningBorderRank.Main`.

The papers can be typeset separately with pdfLaTeX and TikZ. Each source contains its own figures and bibliography. The loop builds both papers.

```sh
cd paper
for paper in main flattenings; do
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$paper.tex" || exit 1
  done
done
```
