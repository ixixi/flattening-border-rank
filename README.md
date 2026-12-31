# Real tensor approximation and rank bounds from all flattenings

**Two complex products give an exact answer. How many real products get within 10%?** For a nonzero real binary harmonic tensor of order 100, the answer is [62](FlatteningBorderRank/Algebra/RealCases.lean). The infimum of relative Frobenius error falls from about 11.52% at 61 terms to 8.78% at 62. Neither infimum is attained, yet 62 terms suffice to cross the threshold.

The example belongs to the family

$$
T_d(c)=\mathrm{Re}\left(c(e_0+\mathrm i e_1)^{\otimes d}\right),\qquad c\in\mathbb C\setminus\lbrace 0\rbrace.
$$

The first four papers ask how the field, the size of the coefficients and symmetry constrain a sum of products. The fifth starts with a different measure of complexity. If every matrix obtained by splitting the factors has small rank, how many products suffice?

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in these five papers has a [Lean proof](FlatteningBorderRank.lean). The [proof guide](FORMALIZATION.md) maps all 63 results to their declarations. The proofs use [pinned versions of Mathlib and SimApprox](lake-manifest.json) and assume no unproved external theorem. The [declaration checks](checks/Verify.lean) find no transitive axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. [Rerun the checks](#build-and-check).

## Five ways into the papers

- **[Exact low-rank approximation errors](paper/approximation.pdf)** · [TeX](paper/approximation.tex) · [Proof guide](FORMALIZATION.md#error). The squared relative infimum with $k$ real products is the probability of at least $k$ heads in $d-1$ fair tosses. For $2\le k<d$ every coefficient diverges in magnitude along every minimizing sequence of $k$ terms with unit factors.
- **[Symmetry and uniqueness under a coefficient cap](paper/symmetry.pdf)** · [TeX](paper/symmetry.tex) · [Proof guide](FORMALIZATION.md#symmetry). With unit real factors and coefficients bounded in magnitude by $A|c|$, two terms for $d>2$ always admit an optimal difference of symmetric powers. For three terms and sufficiently large caps, any strict relaxation of the cap opens a one-parameter family of decompositions of a fixed minimizer in order four. In order five uniqueness survives even without the cap, up to signs and permutations.
- **[Symmetry breaking in three-term approximation](paper/breaking.pdf)** · [TeX](paper/breaking.tex) · [Proof guide](FORMALIZATION.md#breaking). Keep the same cap with $0<A\le13/10$ and take $d\ge18$. No optimal three-term sum is symmetric. Requiring powers increases the minimum squared error by more than $A^2|c|^2/100$.
- **[Maximizing the minimum absolute derivative at the roots of a polynomial](paper/nodes.pdf)** · [TeX](paper/nodes.tex) · [Proof guide](FORMALIZATION.md#nodes). The large-cap analysis leads to a problem about monic polynomials with real roots whose squares sum to one. Which roots make the smallest derivative magnitude at a root as large as possible? Odd degrees give scaled Chebyshev extrema. The four optimal roots are proportional to $-\sqrt5,-1,1,\sqrt5$.
- **[A path expansion for tensor rank from all flattenings](paper/flattenings.pdf)** · [TeX](paper/flattenings.tex) · [Proof guide](FORMALIZATION.md#cuts). If every cut rank of a qubit tensor is at most $r\ge2$, its complex border rank is at most $(12^r-4^r)/32$, independently of the number of qubits. Integer tensors supported on words of weight at most three force at least quadratic growth in $r$.

Use [v1.2.1](https://github.com/ixixi/flattening-border-rank/tree/v1.2.1) for the matching papers, proof guide and Lean library. [Commit 827d6e6](https://github.com/ixixi/flattening-border-rank/tree/827d6e6cb16712d6fda4d5f9957e68de27e23f2f) pins the Lean sources, dependency versions and checks. The code commit retains the v1.2.0 papers.

Start with [Error](#real-approximation-at-every-budget) for the harmonic family. [Symmetry](#how-large-must-the-coefficients-be) fixes the order and varies the coefficient cap. [Breaking](#symmetry-breaking-with-three-terms) also lets the order grow. [Nodes](#an-extremal-problem-for-interpolation-nodes) solves the underlying polynomial problem independently. [Cuts](#bounds-from-all-flattenings) applies to arbitrary finite local dimensions.

## Real approximation at every budget

Let $d\ge1$, $c\in\mathbb C$ and $T_d(c)=\mathrm{Re}(c(e_0+\mathrm i e_1)^{\otimes d})$. With at most $k$ real products, the infimum of squared Frobenius error is

$$
\lvert c\rvert^2\sum_{j=k}^{d-1}\binom{d-1}{j}.
$$

The sum is zero for $k\ge d$. The infimum is a minimum in the closure. Under the ordinary rank constraint it is attained exactly for $k=0$, $k=1$, $k\ge d$ or $c=0$.

Assume $c\ne0$. Both real ranks are $d$. Both complex ranks are two when $d\ge2$. For $1\le k<d$ the nearest tensors in the real closure form a $(d-1)$-torus with exactly $d$ symmetric members. The symmetric members are also the closest binary forms with a real root of multiplicity at least $d-k+1$ in the Bombieri–Weyl metric.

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

Fix $d$, $c\ne0$ and $1\le k\le d$. Write each summand as a signed real coefficient times a product of unit vectors. For $2\le k<d$, even the smallest absolute coefficient tends to infinity along **every** minimizing sequence for the uncapped problem.

Cap each absolute coefficient at $A\lvert c\rvert$. Define the excess by dividing the squared error by $\lvert c\rvert^2$ and subtracting the binomial sum above. Let $G(A)$ be the minimum excess over sums of $k$ products, and $G^{\rm sym}(A)$ the minimum for $k$ signed symmetric powers. The normalized minima are [independent of the nonzero amplitude](FlatteningBorderRank/Algebra/CapUniform.lean) at every $A\ge0$.

At [zero cap](FlatteningBorderRank/Algebra/CapZero.lean) all coefficients vanish. The unique minimizing tensor is zero, with arbitrary unit factors. Every coefficient in a minimizing sum of products has magnitude at least $\min\lbrace A,1\rbrace\lvert c\rvert$. Thus every term reaches the cap for $0\le A\le1$.

**For two terms, imposing symmetry costs nothing at any cap.** When $d\ge2$, any pair of products can be replaced by signed symmetric powers with the same absolute coefficients and no larger error. In the matrix case $d=2$ the normalized excess is $2(1-\min\lbrace A,1\rbrace)^2$.

For $d\ge3$, both coefficients of any optimal pair reach the cap. When $A>0$, take the unique $0<\theta<\pi/d$ satisfying $A\cos^{d-1}(\theta)\sin\theta=\cos(d\theta/2)$. Then

$$
G(A)=G^{\rm sym}(A)=d+2A^2(1-\cos^d\theta)-4A\sin(d\theta/2).
$$

**All optimal pairs are known for every positive cap when $d\ge3$.** They arise from one difference of symmetric powers by rotating the factors with phases of product one, interchanging the terms and compensating factor signs in the coefficients. The [minimizing tensors](FlatteningBorderRank/Algebra/CapPairModel.lean) form a $(d-1)$-torus with exactly $d$ symmetric points. Every tensor on this torus has a unique two-term representation by unit products up to signs and order, even if the second representation has no coefficient bound.

**For fixed $d,k$ with $2\le k<d$, the two minima agree at all sufficiently large finite caps.** Set $t=A^{-1/(k-1)}$. There is a function $F$ analytic at zero with

$$
G(A)=G^{\rm sym}(A)=F(t^2)=\binom d{k+1}V_k t^2+B t^4+O_{d,k}(t^6).
$$

The threshold and the remainder bound work for every nonzero $c$. The proof gives no numerical threshold. The [fourth-order coefficient](FlatteningBorderRank/Algebra/CapCoefficients.lean) $B$ can have either sign. It is $1/4$ for $(d,k)=(3,2)$ and $-168$ for $(8,2)$.

At these caps the minimizing tensors form a $(d-1)$-torus with exactly $d$ symmetric members. Each minimizing tensor has a unique feasible representation with $k$ terms up to permutations and compensated signs. After ordering by the common nodes, both coefficients attain the cap for $k=2$. For $k\ge3$ exactly the $k-2$ interior terms do.

**What if a second representation has no coefficient bound?** Keep one minimizing tensor fixed, with $c\ne0$, $2\le k<d$ and $A$ sufficiently large. The [answer](FlatteningBorderRank/Algebra/CapIdentification.lean) changes at $d=2k-1$.

- At $d\ge 2k-1$, the representation remains unique up to signs and order.
- At $d\le 2k-2$, every strict relaxation of the coefficient bound permits infinitely many inequivalent representations. The family passes continuously through the feasible one at parameter zero. At each other parameter some weight exceeds $A\lvert c\rvert$ in magnitude.

The [local description](FlatteningBorderRank/Algebra/PronyDimension.lean) is more precise on the side $d\le2k-2$. In fixed frames the moments of orders $d+1$ through $2k-1$ give $2k-d-1$ free coordinates. Slopes and affine weights depend analytically on these coordinates.

## Symmetry breaking with three terms

For $d\ge18$, $c\ne0$ and $0 < A\le13/10$, **no minimizing tensor is symmetric**. This excludes even symmetric sums of nonsymmetric products. The separate comparison of [minimum squared errors](FlatteningBorderRank/Algebra/TripleBreak.lean) restricts each product to a power on one side and allows general products on the other. Both problems use the same coefficient cap.

$$
E_d^{\rm sym}(A,c)-E_d(A,c)>\frac{A^2\lvert c\rvert^2}{100}.
$$

A [construction](FlatteningBorderRank/Algebra/TripleWitness.lean) singles out one slot. Conversely, divide all coefficients by $A\lvert c\rvert$. Suppose the weighted products nearly cancel and the sum of their absolute weights exceeds two by a fixed margin. Deleting [one exceptional slot](FlatteningBorderRank/Algebra/TripleSlot.lean) makes the remaining unit products nearly parallel up to sign.

**How large is the loss from requiring powers?** Keep the amplitude nonzero and let $m_\infty=3-3\cdot 2^{-1/3}$. For positive caps with $\limsup_{d\to\infty} A_d\sqrt{m_\infty}\le1$, the [limit for powers](FlatteningBorderRank/Algebra/TripleSymLimit.lean) and the [limit for general products](FlatteningBorderRank/Algebra/TripleSublinear.lean) give

$$
\frac{E_d^{\rm sym}(A_d,c)-E_d(A_d,c)}{A_d^2\lvert c\rvert^2}\longrightarrow m_\infty.
$$

This sufficient condition allows the caps to approach $1/\sqrt{m_\infty}$ from above. The endpoint lies strictly between $5/4$ and $13/10$.

For positive caps with $A_d/d\to a>0$, the scaled difference $d(E_d^{\rm sym}-E_d)/(A_d^2\lvert c\rvert^2)$ has a positive limit exactly for $a<a_{\ast}$. For $a\ge a_{\ast}$ this limit is zero. The [critical ratio](FlatteningBorderRank/Algebra/TripleCritical.lean) satisfies the [certified bounds](FlatteningBorderRank/Algebra/TripleDecimal.lean)

$$
0.19805009405654215 < a_{\ast} < 0.19805009405654216.
$$

For every fixed $0<a<a_{\ast}$ and all sufficiently large $d$, the [strict gap and exclusion of symmetric outputs](FlatteningBorderRank/Algebra/TripleFrontier.lean) hold throughout $0<A\le ad$. At each fixed order above three, sufficiently large caps admit an optimal sum of powers. Whether the first such cap divided by the order tends to the critical ratio remains open.

## An extremal problem for interpolation nodes

For $k\ge2$ the constant $V_k$ is the least sum of squares of $k$ centered real nodes with $\prod_{j\ne i}\lvert y_i-y_j\rvert\ge 1$ at each node. Equivalently, take any $k$ real numbers with $\sum_i x_i^2=1$ and form $\omega(X)=\prod_i(X-x_i)$. The largest possible value of $\min_i\lvert\omega'(x_i)\rvert$ is $(\sqrt{V_k})^{1-k}$. Its maximizers are the optimal nodes divided by $\sqrt{V_k}$, up to permutation.

As $A\to\infty$, consider sums respecting the cap with excess divided by $G(A)$ tending to one. After relabeling the terms at each step, the absolute coefficients divided by $A\lvert c\rvert$ have the following limits.

| Terms | Optimal nodes | Two endpoints | Interior |
|---|---|---|---|
| $k=2$ | $-1/2$ and $1/2$ | $1$ | None |
| Odd $k\ge3$ | Scaled Chebyshev extrema | $1/2$ | $1$ |
| Even $k\ge4$ | Endpoints and roots of a reflected Jacobi pair, scaled together | $a_{k-1}$ | $1$ |

For even $k\ge4$, put $n=k-1$. Then an integral balance determines $0<a_n<1/2$. Along odd $n$ we have $n^3(1/2-a_n)\to 8/\pi^2$.

For example, with $k=11$ the **least** cap required to halve a small allowed excess in normalized squared error grows by a factor tending to 32. This limit concerns fixed $d>11$.

## Lean results for the harmonic family and the nodes

| Result | Lean file and principal declarations in `FlatteningBorderRank.RealExample` |
|---|---|
| The harmonic family | [BinaryHarmonic](FlatteningBorderRank/Algebra/BinaryHarmonic.lean) · `binaryHarmonic_iff` |
| Three products at finite caps | [TripleBreak](FlatteningBorderRank/Algebra/TripleBreak.lean) · `gap_three_break`, `gap_three_asymmetric` |
| Limiting costs | [TripleLinear](FlatteningBorderRank/Algebra/TripleLinear.lean) · `tripleLinear`, [TripleSymLinear](FlatteningBorderRank/Algebra/TripleSymLinear.lean) · `tripleSymLinear`, [TripleSublinear](FlatteningBorderRank/Algebra/TripleSublinear.lean) · `tripleSublinear` |
| Sharp ratio and uniform interval | [TripleCritical](FlatteningBorderRank/Algebra/TripleCritical.lean) · `tripleH_lt_iff`, [TripleFrontier](FlatteningBorderRank/Algebra/TripleFrontier.lean) · `gap_three_uniform` |
| Local coordinates for each fixed minimizer | [PronyDimension](FlatteningBorderRank/Algebra/PronyDimension.lean) · `capMinimum_dimension` |
| Zero cap and arbitrary unit factors | [CapZero](FlatteningBorderRank/Algebra/CapZero.lean) · `zeroCap_minimum`, `zeroCap_values` |
| Coefficients at every cap | [CapSmall](FlatteningBorderRank/Algebra/CapSmall.lean) · `gap_weight_lower`, `gap_small_saturation` |
| Two terms at every cap | [CapPair](FlatteningBorderRank/Algebra/CapPair.lean) · `pairLower`, `pairReach_witness`, `gap_pair_symmetry` |
| Two terms in order two | [CapPairMatrix](FlatteningBorderRank/Algebra/CapPairMatrix.lean) · `gap_pair_matrix` |
| Saturation and optimal angle for two terms | [CapPairExact](FlatteningBorderRank/Algebra/CapPairExact.lean) · `gap_pair_saturation`, `gap_pair_exact`, [CapPairAngle](FlatteningBorderRank/Algebra/CapPairAngle.lean) · `gap_pair_angle` |
| Two-term orbit and uniqueness | [CapPairModel](FlatteningBorderRank/Algebra/CapPairModel.lean) · `gap_pair_classification`, `gap_pair_representations`, `gap_pair_unique` |
| Stabilizer and uniqueness for independent pairs | [CapPairStable](FlatteningBorderRank/Algebra/CapPairStable.lean) · `pairStable`, [CapPairUnique](FlatteningBorderRank/Algebra/CapPairUnique.lean) · `pairUnique` |
| Matching lines at distinct sites | [CapManyUnique](FlatteningBorderRank/Algebra/CapManyUnique.lean) · `manyUnique` |
| Moving the slopes with fixed moments | [CapMovingNodes](FlatteningBorderRank/Algebra/CapMovingNodes.lean) · `capNodeMap_moment`, [CapMovingPowers](FlatteningBorderRank/Algebra/CapMovingPowers.lean) · `capMovingPowers` |
| Uniqueness and strict relaxation | [CapIdentification](FlatteningBorderRank/Algebra/CapIdentification.lean) · `capMinimum_unique`, `capMinimum_many` |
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

Let $X$ be a real or complex tensor of order $d\ge1$. Suppose all flattenings have rank at most $r\ge1$ and every single-site flattening has rank at most $\ell\ge1$. One can always take $\ell=r$. For $d,r,\ell\ge2$, put $t=\min\lbrace d,2r-2\rbrace$ and $A(r)=(3^r-1)/2$. The [path expansion](FlatteningBorderRank/PathRanks.lean) gives

$$
\underline R_{\mathbb C}(X_{\mathbb C})\le\ell^{t-2}A(r),
\qquad R_{\mathbb F}(X)\le(d-t+1)\ell^{t-2}A(r).
$$

Here $\mathbb F$ is the input field. The first bound concerns border rank, complexifying a real input. The second concerns ordinary rank. If any one of $d,r,\ell$ equals one, one product suffices.

For **qubits** the [uniform border bound](FlatteningBorderRank/PathCompare.lean) at $\ell=2$ is

$$
P_2(r)=\frac{12^r-4^r}{32}.
$$

Taking the smaller of the path and interpolation bounds gives 48, 640 and 7,744 at $r=3,4,5$, respectively. At $r=32$ the path count improves the interpolation bound by a factor between 1,004.69 and 1,004.70. At $r=3$ the numbers 48 and 52 compare the two general formulas. For the sharper result on complex border rank, see [Qi, Theorem 1.4](https://arxiv.org/pdf/1311.2566#page=2) and the discussion after §8 of the [paper](paper/flattenings.pdf).

### Comparing the upper bounds

The interpolation argument can still give a smaller count at low ranks. Set $K_\ell^{\ast}(1)=1$ and write

$$
D(r)=\binom{2r-2}{r-1},\qquad K_\ell^*(r)=\ell^{2r-3}D(r)\quad(r\ge2).
$$

The [interpolation bounds](FlatteningBorderRank/Refinement.lean) give complex border rank at most $K_\ell^{\ast}(r)$, complexifying real input, and ordinary rank at most $\min\lbrace \ell^{d-1},d K_\ell^{\ast}(r)\rbrace$ over the original field. For fixed local support cap $\ell$, the border bound is at most $(4\ell^2)^{r-1}$. For $r,\ell\ge2$, put $t=\min\lbrace d,2r-2\rbrace$. The ordinary rank is also at most

$$
(d-t+1)\ell^{t-1}D(r).
$$

**For $r\ge3$ and $\ell\ge2$ the ordinary rank is at most half this last quantity.** The [two branches](FlatteningBorderRank/SiteBranches.lean) lose at least one and two matrix directions, respectively. Combining these savings with a [count for conjugate pairs](FlatteningBorderRank/Interpolation/Reduced.lean) gives the factor $D(r)/2$ over both fields. See [HalfRank](FlatteningBorderRank/HalfRank.lean) for `half_order_complex` and `half_order_real`. The border rank estimate uses the full factor $D(r)$.

In Lean, `local_complex` and `local_real` use the singleton ranks. The unrestricted specializations are `sharp_complex` and `sharp_real`. See `support_rank`, `order_complex` and `order_real` for the other ordinary bounds. See the [comparison with Cala](FlatteningBorderRank/Comparison.lean) and the exponents for He in [LocalLower](FlatteningBorderRank/LocalLower.lean).

For $\ell=2$ and $d,r\ge2$, the path formula improves the uniform interpolation bound exactly from $r=5$ onward, and the order-dependent ordinary bound exactly from $r=8$ onward. The [full comparison](FlatteningBorderRank/PathCompare.lean) includes larger singleton caps and the direct expansion with $\ell^{d-1}$ products.

### Lower bounds

**A lower bound already holds on qubits.** For $r\ge3$ there are tensors on $r-2$ binary factors with entries in the nonnegative integers supported on strings of weight at most three, all flattening ranks at most $r$, and complex border rank at least

$$
\left\lceil \frac{r^2-5r+12}{6} \right\rceil.
$$

On each cut, rows and columns of weight at most one cover the allowed entries. A dimension count on this support gives the lower bound. Thus every fixed $\ell\ge2$ requires at least quadratic growth in $r$. Whether exponential growth is necessary remains open here.

A [single witness](FlatteningBorderRank/CutAttainment.lean) can have positive integer entries on the whole support and attain the largest rank that support permits on each cut. With $d=r-2$, its maximum flattening rank is $\min\lbrace d+2,2^{\lfloor d/2\rfloor}\rbrace$. In particular the maximum is eight for both six and seven qubits.

**Which qubit construction gives the strongest of three lower bounds?** Compare orders freely at a fixed rank cap $r\ge3$. The diagonal construction gives $r$. For $2^m\le r < 2^{m+1}$, the [full-coordinate count](FlatteningBorderRank/CutComparison.lean) gives $\lceil 4^m/(m+1)\rceil$ on $2m+1$ qubits. The diagonal beats this count only at $r=3,7$ and ties it only at $r=6$.

The weight-three count above beats the diagonal exactly for $r\ge10$. It [beats both](FlatteningBorderRank/CutComparison.lean#L173) exactly at $13\le r\le15$, $21\le r\le31$ and $r\ge35$, and ties the stronger of the other two at $12$ and $20$. At $r=13$ the weight restriction first gives the larger bound. At $r=16$ the full-coordinate bound jumps from 16 to 52.

| Cut bound | Diagonal | Full coordinates | Weight at most three |
|---|---:|---:|---:|
| 12 | 12 | **16** | **16** |
| 13 | 13 | 16 | **20** |
| 16 | 16 | **52** | 32 |
| 32 | 32 | **171** | 146 |
| 64 | 64 | 586 | **632** |

There is also a [limit to this counting argument](FlatteningBorderRank/CutCounting.lean). Let $r\ge1$ and write $b=\sum_i(n_i-1)$ for positive local dimensions $n_i$. Suppose the entries on $U$ can be assigned arbitrary nonnegative integers while keeping the prefix flattening ranks at most $r$. The other entries may depend on the assignment. Then $\lvert U\rvert\le 1+b r^2$, so $k(b+1)<\lvert U\rvert$ forces $k<r^2$. The conclusion limits what the test can certify and gives no upper bound on the border rank.

The [count for individual prefix rank bounds](FlatteningBorderRank/CutCounting.lean#L304) can be smaller. For $q_0=q_d=1$ and positive bounds $q_i\le n_i q_{i-1}$ it gives

$$
\lvert U\rvert\le 1+\sum_{i=1}^d(n_i q_{i-1}-q_i)q_i.
$$

For eight qubits at $r=10$, the successive bounds $1,2,4,8,10,8,4,2,1$ give at most 220 free coordinates, so this test can certify a lower bound of at most 25.

- A [diagonal across one cut](FlatteningBorderRank/QubitDiagonal.lean) attains ordinary and complex border rank $r$ on $2u$ qubits for $u\ge1$ and $r\le2^u$. In particular, a uniform bound at $r=3$ must be at least three.
- The [selected-coordinate obstruction](FlatteningBorderRank/Unequal.lean) applies to unequal positive local dimensions.
- [LocalLower](FlatteningBorderRank/LocalLower.lean) proves `LocalLower.binary`, `LocalLower.quadratic` and `LocalLower.universal_bound`. For five qubits `LocalLower.five_qubits` gives a lower bound of six at $r=4$.
- The [complex W tensor](FlatteningBorderRank/WExample.lean) has border rank two and ordinary rank $d$ for $d\ge2$.
- [Three-axis examples](FlatteningBorderRank/Lower.lean) give a necessary bound of at least $r^3/(3r-2)$. At $r=3$, the [alternating tensor](FlatteningBorderRank/Alternating.lean) has complex border rank at least five.
- The [approximation corollary](FlatteningBorderRank/Approximation.lean#L164) starts from a common approximant supplied by [SimApprox v1.1.0](https://github.com/ixixi/simultaneous-flattening-approximation/tree/v1.1.0). A [product of local maps](FlatteningBorderRank/Approximation.lean#L81) moves it into the input’s local supports without increasing the error or any cut rank. The resulting tensor satisfies the rank bounds for any singleton cap on either the input or the resulting tensor. The [path bounds](FlatteningBorderRank/PathApproximation.lean) apply to this same tensor for $r,\ell\ge2$. The [halved ordinary bound](FlatteningBorderRank/HalfApproximation.lean) applies to that same tensor when $r\ge3$ and $\ell\ge2$.

## Build and check

The project uses [Lean 4.37.1](lean-toolchain) and the dependency revisions in [lake-manifest.json](lake-manifest.json). Run these commands from the repository root with Lean and Lake available. The first command downloads cached mathlib artifacts.

```sh
lake exe cache get
lake build FlatteningBorderRank +SimApprox.Hilbert +SimApprox.Obstruction
lake env lean -DautoImplicit=false -DwarningAsError=true checks/Verify.lean
```

The checks cover all 2,012 explicitly named library declarations, including private lemmas and all three named instances, and 39 selected SimApprox declarations. Generated constructors, projections and anonymous examples have no separate checks. The final listing gives source locations from the compiled Lean modules.

For each declaration, Lean prints the type (`#check`), a formatted view of the body or structure (`#print`), and its transitive axiom dependencies (`#print axioms`). The formatted output can abbreviate subterms with `⋯`. Follow the links in the [proof guide](FORMALIZATION.md) to read the source.

The four [target propositions](FlatteningBorderRank/Targets.lean) are proved in [Main.lean](FlatteningBorderRank/Main.lean). Import `FlatteningBorderRank.PathRanks` for the path bounds, `FlatteningBorderRank.HalfRank` for the alternative ordinary bound or `FlatteningBorderRank.PathApproximation` for the path bounds on common approximants. The Lean dependency stays at SimApprox v1.1.0. The revised [v1.1.1 paper](https://github.com/ixixi/simultaneous-flattening-approximation/tree/v1.1.1) uses the same Lean sources.

The papers can be typeset separately with pdfLaTeX and TikZ. Each source contains its own figures and bibliography. The loop builds all five papers.

```sh
cd paper
for paper in approximation nodes symmetry breaking flattenings; do
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$paper.tex" || exit 1
  done
done
```

## Comparator

The [challenge](HarmonicReview/Challenge.lean) states ten representative theorems from the five papers using only Mathlib. The [solution](HarmonicReview/Solution.lean) proves them using the library above. See [formalization.yaml](formalization.yaml) for the scope of each statement and [comparator.json](comparator.json) for the comparison targets.

## Zenodo records and licenses

The five papers by YURI ODAGIRI, including their TeX sources and PDFs, are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean code and project configuration are licensed under [Apache-2.0](LICENSE).

| Paper | Zenodo DOI |
|---|---|
| Error | [10.5281/zenodo.25720623](https://doi.org/10.5281/zenodo.25720623) |
| Nodes | [10.5281/zenodo.25720625](https://doi.org/10.5281/zenodo.25720625) |
| Symmetry | [10.5281/zenodo.25720628](https://doi.org/10.5281/zenodo.25720628) |
| Breaking | [10.5281/zenodo.25720630](https://doi.org/10.5281/zenodo.25720630) |
| Cuts | [10.5281/zenodo.25720637](https://doi.org/10.5281/zenodo.25720637) |
