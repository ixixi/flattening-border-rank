module

public import FlatteningBorderRank.Algebra.RealOptimal
public import FlatteningBorderRank.Algebra.NodeExtremal
public import FlatteningBorderRank.Algebra.CapPair
public import FlatteningBorderRank.Algebra.TripleBreak
public import FlatteningBorderRank.PathRanks
public import FlatteningBorderRank.LocalLower

/-! The definitions agree by reduction with the original tensor and node
definitions. The maximizer statement combines the sharp bound and its
equality criterion. The three-term statement also asserts attainment. -/

@[expose] public section
noncomputable section
namespace HarmonicReview
open Finset

variable {d k : ℕ} {m : Fin d → ℕ} {𝕂 : Type}

/-- One coordinate per axis, with local dimension m i on axis i. -/
abbrev FullIdx (m : Fin d → ℕ) := (i : Fin d) → Fin (m i)

/-- A tensor in coordinates over the specified scalar type. -/
abbrev Arr (𝕂 : Type) (m : Fin d → ℕ) := FullIdx m → 𝕂

/-- Squared Frobenius norm, summed over all coordinates. -/
def sqF [NormedField 𝕂] (X : Arr 𝕂 m) : ℝ :=
  ∑ a : FullIdx m, ‖X a‖ ^ 2

/-- Ordinary rank at most k over the scalar field, allowing an empty sum. -/
def RankLE [Field 𝕂] (k : ℕ) (X : Arr 𝕂 m) : Prop :=
  ∃ s : ℕ, s ≤ k ∧ ∃ v : Fin s → (i : Fin d) → Fin (m i) → 𝕂,
    ∀ a : FullIdx m, X a = ∑ j : Fin s, ∏ i : Fin d, v j i (a i)

/-- Euclidean border rank at most k over the same field. -/
def BorderRankLE [NormedField 𝕂] (k : ℕ) (X : Arr 𝕂 m) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Y : Arr 𝕂 m, RankLE k Y ∧ sqF (X - Y) < η

/-! ## Exact low-rank approximation errors -/

/-- The format of a binary tensor of order d. -/
abbrev binary (d : ℕ) : Fin d → ℕ := fun _ => 2

/-- The real part of c times the d-fold tensor power of (1, i). -/
def T (d : ℕ) (c : ℂ) : Arr ℝ (binary d) :=
  fun a => (c * ∏ j, if a j = 0 then 1 else Complex.I).re

/-- The unnormalised upper tail of row d - 1 of Pascal's triangle. -/
def binTail (d k : ℕ) : ℝ := ↑(∑ j ∈ Ico k d, (d-1).choose j)

/-- Exact infimum of the squared error at ordinary real rank at most k. -/
theorem optimal_glb (hd : 0 < d) (c : ℂ) (k : ℕ) :
    IsGLB {e : ℝ | ∃ Y : Arr ℝ (binary d), RankLE k Y ∧ sqF (T d c - Y) = e}
      (Complex.normSq c * binTail d k) :=
  FlatteningBorderRank.RealExample.optimal_glb hd c k

/-- At real border rank at most k the same value is a minimum. -/
theorem optimal_minimum (hd : 0 < d) (c : ℂ) (k : ℕ) :
    IsLeast {e : ℝ | ∃ Y : Arr ℝ (binary d), BorderRankLE k Y ∧ sqF (T d c - Y) = e}
      (Complex.normSq c * binTail d k) :=
  FlatteningBorderRank.RealExample.optimal_minimum hd c k

/-- Exactly when the ordinary rank constraint permits attainment. -/
theorem optimal_attained_iff (hd : 0 < d) (c : ℂ) (k : ℕ) :
    (∃ Y : Arr ℝ (binary d), RankLE k Y ∧ sqF (T d c - Y) = Complex.normSq c * binTail d k) ↔
      k = 0 ∨ k = 1 ∨ d ≤ k ∨ c = 0 :=
  FlatteningBorderRank.RealExample.optimal_attained_iff hd c k

/-! ## Maximizing the smallest absolute derivative at a root -/

/-- The minimum of |P'(y j)| for the monic polynomial with listed roots y,
counting repetitions. The hypothesis ensures that the index set is nonempty. -/
def leastNodeDerivative (hk : 2 ≤ k) (y : Fin k → ℝ) : ℝ :=
  univ.inf' (show (univ : Finset (Fin k)).Nonempty from ⟨⟨0,Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk⟩,mem_univ _⟩)
    fun j => |Polynomial.eval (y j) (Polynomial.derivative (Lagrange.nodal univ y))|

/-- On the unit sphere there is a centred maximizer, unique up to relabelling.
The comparison ranges over every unit tuple, even with repeated roots. -/
theorem leastNodeDerivative_max (hk : 2 ≤ k) :
    ∃ x : Fin k → ℝ, (∑ j, x j ^ 2) = 1 ∧ (∑ j, x j) = 0 ∧
      ∀ y : Fin k → ℝ, (∑ j, y j ^ 2) = 1 →
        leastNodeDerivative hk y ≤ leastNodeDerivative hk x ∧
        (leastNodeDerivative hk y = leastNodeDerivative hk x ↔
          ∃ e : Equiv.Perm (Fin k), ∀ j, y j = x (e j)) := by
  let x := fun j => FlatteningBorderRank.RealExample.optNodes k j / Real.sqrt (FlatteningBorderRank.RealExample.V k)
  have hx : ∑ j, x j ^ 2 = 1 := by
    simp only [x,div_pow,Real.sq_sqrt (FlatteningBorderRank.RealExample.V_pos hk).le]
    simp only [div_eq_mul_inv,← sum_mul,FlatteningBorderRank.RealExample.optNodes_sq hk,
      mul_inv_cancel₀ (FlatteningBorderRank.RealExample.V_pos hk).ne']
  have he : leastNodeDerivative hk x = (Real.sqrt (FlatteningBorderRank.RealExample.V k) ^ (k-1))⁻¹ :=
    (FlatteningBorderRank.RealExample.leastNodeDerivative_bound hk hx).2.1.mpr ⟨Equiv.refl _,fun _ => rfl⟩
  refine ⟨x,hx,(FlatteningBorderRank.RealExample.leastNodeDerivative_bound hk hx).2.2 he,?_⟩
  intro y hy
  rw [he]
  exact ⟨(FlatteningBorderRank.RealExample.leastNodeDerivative_bound hk hy).1,
    (FlatteningBorderRank.RealExample.leastNodeDerivative_bound hk hy).2.1⟩

/-! ## Coefficient constraints and symmetry for two terms -/

/-- A point on the complex unit circle as a real unit vector. -/
def dir (z : Circle) (i : Fin 2) : ℝ :=
  if i = 0 then (z : ℂ).re else (z : ℂ).im

/-- A sum of k real products of unit vectors with signed coefficients w. -/
def weightedSum (w : Fin k → ℝ) (u : Fin k → Fin d → Circle) : Arr ℝ (binary d) :=
  fun a => ∑ j, w j * ∏ i, dir (u j i) (a i)

/-- Squared error in excess of the unconstrained infimum, divided by |c|². -/
def gapError (c : ℂ) (k : ℕ) (Y : Arr ℝ (binary d)) : ℝ :=
  sqF (T d c - Y) / Complex.normSq c - binTail d k

/-- Infimum of the normalized excess over products with each coefficient
of magnitude at most A times the modulus of c. -/
def gap (d k : ℕ) (c : ℂ) (A : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ (w : Fin k → ℝ) (u : Fin k → Fin d → Circle),
    (∀ j, |w j| ≤ A * ‖c‖) ∧ gapError c k (weightedSum w u) = e}

/-- Same infimum restricted to powers. Within each term the unit vector
must be the same on all axes. -/
def symGap (d k : ℕ) (c : ℂ) (A : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ (w : Fin k → ℝ) (z : Fin k → Circle),
    (∀ j, |w j| ≤ A * ‖c‖) ∧ gapError c k (weightedSum w (fun j (_ : Fin d) => z j)) = e}

variable {c : ℂ} {A : ℝ}

/-- With two terms the power restriction costs nothing at any nonnegative cap. -/
theorem gap_pair_symmetry (hd : 2 ≤ d) (hc : c ≠ 0) (hA : 0 ≤ A) :
    gap d 2 c A = symGap d 2 c A :=
  FlatteningBorderRank.RealExample.gap_pair_symmetry hd hc hA

/-! ## Symmetry breaking for three terms -/

/-- A tensor admitting a feasible representation and attaining the product optimum. -/
def CapMinimum (c : ℂ) (k : ℕ) (A : ℝ) (Y : Arr ℝ (binary d)) : Prop :=
  (∃ (w : Fin k → ℝ) (u : Fin k → Fin d → Circle), (∀ j, |w j| ≤ A * ‖c‖) ∧
    Y = weightedSum w u) ∧ gapError c k Y = gap d k c A

/-- Invariance of the tensor under all permutations of its axes. -/
def Symmetric (Y : Arr ℝ (binary d)) : Prop :=
  ∀ p : Equiv.Perm (Fin d), (fun a => Y (fun i => a (p.symm i))) = Y

/-- Three powers incur a strict cost relative to three general products. -/
theorem gap_three_break (hd : 18 ≤ d) (hc : c ≠ 0) (hA : 0 < A) (hb : A ≤ 13/10) :
    A^2/100 < symGap d 3 c A - gap d 3 c A :=
  FlatteningBorderRank.RealExample.gap_three_break hd hc hA hb

/-- In the same range a minimum exists and no minimizing tensor is symmetric. -/
theorem gap_three_asymmetric (hd : 18 ≤ d) (hc : c ≠ 0) (hA : 0 < A) (hb : A ≤ 13/10) :
    (∃ Y : Arr ℝ (binary d), CapMinimum c 3 A Y) ∧
    ∀ Y : Arr ℝ (binary d), CapMinimum c 3 A Y → ¬ Symmetric Y := by
  obtain ⟨w,u,hw,he⟩ := FlatteningBorderRank.RealExample.gap_attained d 3 c hA.le
  exact ⟨⟨weightedSum w u,⟨w,u,hw,rfl⟩,he⟩,
    fun _ hm => FlatteningBorderRank.RealExample.gap_three_asymmetric hd hc hA hb hm⟩

/-! ## Upper and lower bounds from all flattenings -/

/-- Partial coordinate tuples on the specified set of axes. -/
abbrev Coord (m : Fin d → ℕ) (S : Finset (Fin d)) :=
  (i : {j : Fin d // j ∈ S}) → Fin (m i.val)

/-- Matrix unfolding along S against its complement. -/
def flat (S : Finset (Fin d)) (X : Arr 𝕂 m) : Matrix (Coord m S) (Coord m Sᶜ) 𝕂 :=
  Matrix.of fun u v => X fun i =>
    if h : i ∈ S then u ⟨i, h⟩ else v ⟨i, Finset.mem_compl.mpr h⟩

/-- Every unfolding, including both trivial cuts, has rank at most r. -/
def AllCuts [Field 𝕂] (r : ℕ) (X : Arr 𝕂 m) : Prop :=
  ∀ S : Finset (Fin d), (flat S X).rank ≤ r

/-- Path count for cap r. The division is in the natural numbers. -/
def paths (r : ℕ) : ℕ := (3^r - 1) / 2

/-- Border bound retaining order d. Exponent subtraction truncates at zero. -/
def pathAtK (l r d : ℕ) : ℕ := l ^ (min d (2*(r-1))-2) * paths r

/-- Order-independent border bound. -/
def pathK (l r : ℕ) : ℕ := l ^ (2*(r-1)-2) * paths r

/-- Ordinary rank bound in the input field. -/
def pathOrderK (l r d : ℕ) : ℕ :=
  let t := min d (2*(r-1))
  l ^ (t-2) * (d-t+1) * paths r

variable {l r : ℕ}

/-- Complex input. The singleton cuts have the additional bound l. -/
theorem path_complex {X : Arr ℂ m} (hr : 2 ≤ r) (hd : 0 < d) (h : AllCuts r X)
    (hl : 2 ≤ l) (hs : ∀ i, (flat {i} X).rank ≤ l) :
    BorderRankLE (pathAtK l r d) X ∧ BorderRankLE (pathK l r) X ∧ RankLE (pathOrderK l r d) X :=
  FlatteningBorderRank.path_complex hr hd h hl hs

/-- Real input. Border bounds are over the complex numbers after inclusion,
whereas the ordinary decomposition uses real factors. -/
theorem path_real {X : Arr ℝ m} (hr : 2 ≤ r) (hd : 0 < d) (h : AllCuts r X)
    (hl : 2 ≤ l) (hs : ∀ i, (flat {i} X).rank ≤ l) :
    BorderRankLE (m := m) (pathAtK l r d) (fun a => (X a : ℂ)) ∧
    BorderRankLE (m := m) (pathK l r) (fun a => (X a : ℂ)) ∧ RankLE (pathOrderK l r d) X :=
  FlatteningBorderRank.path_real hr hd h hl hs

/-- Binary tensors with natural entries can have every cut rank at most r
but complex border rank greater than any k satisfying this quadratic inequality. -/
theorem quadratic (hr : 3 ≤ r) (hk : 6*k + 5*r < r^2 + 12) :
    ∃ Y : Arr ℕ (binary (r-2)), AllCuts r (m := binary (r-2)) (fun a => (Y a : ℂ)) ∧
      ¬ BorderRankLE (m := binary (r-2)) k (fun a => (Y a : ℂ)) :=
  FlatteningBorderRank.LocalLower.quadratic hr hk

end HarmonicReview
end
end
