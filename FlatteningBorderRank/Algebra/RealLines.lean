module

public import FlatteningBorderRank.Algebra.RealNonattainment
public import Mathlib.Analysis.Complex.Circle

/-! # Lines determined by a binary residual

The two-dimensional contraction form can have only one minimizing
line if its value is strictly larger in the perpendicular direction.
We use unit complex numbers to record oriented unit vectors.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology

variable {d k : ℕ}

def dir (z : Circle) (i : Fin 2) : ℝ := if i = 0 then (z : ℂ).re else (z : ℂ).im

theorem dir_scalar (z : Circle) : scalar (dir z) = z := by
  simp [dir, scalar]

theorem dir_perp_norm (z : Circle) : Complex.normSq (scalar (perp (dir z))) = 1 := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  simp [scalar, perp, dir, add_comm]
  exact hz

theorem unit_direction (x : Fin 2 → ℝ) : ∃ z : Circle, ∑ i, perp (dir z) i * x i = 0 := by
  by_cases h : scalar x = 0
  · have hz : x 0 = 0 ∧ x 1 = 0 := by simpa [scalar, Complex.ext_iff] using h
    exact ⟨1, by simp [Fin.sum_univ_two, hz.1, hz.2]⟩
  let z : Circle := ⟨scalar x / ↑‖scalar x‖, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)])⟩
  refine ⟨z, ?_⟩
  simp [perp, dir, Fin.sum_univ_two, z, Complex.div_ofReal_re, Complex.div_ofReal_im, scalar]
  ring

/-- Subtracting the known lower bound gives a positive semidefinite form. -/
def excess (E : Arr ℝ (format (d+1))) (m : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  sqF (contract x E) - Complex.normSq (scalar x) * m

theorem excess_smul (E : Arr ℝ (format (d+1))) (m a : ℝ) (x : Fin 2 → ℝ) :
    excess E m (a • x) = a^2 * excess E m x := by
  unfold excess
  rw [mul_sub]
  congr 1
  · unfold sqF
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [contract, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [scalar, Complex.normSq_mk, Pi.smul_apply, smul_eq_mul]
    ring

theorem excess_pair (E : Arr ℝ (format (d+1))) (m : ℝ) (x y : Fin 2 → ℝ) :
    excess E m (x - y) + excess E m (x + y) = 2 * (excess E m x + excess E m y) := by
  unfold excess
  rw [sub_add_sub_comm, sub_add_sub_comm (sqF (contract x E)), mul_sub]
  congr 1
  · unfold sqF
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [contract, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply]
    ring
  · simp only [scalar, Complex.normSq_mk, Pi.add_apply, Pi.sub_apply]
    ring

/-- Orientation is the only ambiguity when the perpendicular value is larger. -/
theorem unique_line {E : Arr ℝ (format (d+1))} {m : ℝ} {u v : Circle}
    (hl : ∀ x, 0 ≤ excess E m x) (hu : excess E m (dir u) = 0)
    (hp : 0 < excess E m (perp (dir u))) (hv : excess E m (dir v) = 0) :
    (u : ℂ)^2 = (v : ℂ)^2 := by
  let x := dir u
  let y := dir v
  let a := x 0 * y 0 + x 1 * y 1
  let b := x 0 * y 1 - x 1 * y 0
  have hn : x 0 * x 0 + x 1 * x 1 = 1 := by
    change Complex.normSq (scalar (dir u)) = 1
    rw [dir_scalar, Circle.normSq_coe]
  have hde : y - a • x = b • perp x := by
    funext i
    fin_cases i
    · simp [perp, a, b]
      linear_combination -y 0 * hn
    · simp [perp, a, b]
      linear_combination -y 1 * hn
  have hp' := excess_pair E m y (a • x)
  rw [hde, excess_smul, excess_smul, hv, hu] at hp'
  have hb : b = 0 := by
    by_contra h
    have hpos := mul_pos (sq_pos_of_ne_zero h) hp
    linarith only [hp', hpos, hl (y + a • x)]
  rw [hb, zero_smul] at hde
  have he := sub_eq_zero.mp hde
  have ha : a^2 = 1 := by
    have hym : Complex.normSq (scalar y) = 1 := by rw [dir_scalar, Circle.normSq_coe]
    rw [he] at hym
    simp only [scalar, Complex.normSq_mk, Pi.smul_apply, smul_eq_mul] at hym
    linear_combination hym - a^2 * hn
  have hzy : (v : ℂ) = (a : ℂ) * (u : ℂ) := by
    rw [← dir_scalar v, ← dir_scalar u]
    change scalar y = (a : ℂ) * scalar x
    rw [he]
    apply Complex.ext <;> simp [scalar]
  rw [hzy, mul_pow, ← Complex.ofReal_pow, ha, Complex.ofReal_one, one_mul]

/-- Move slot `p 0` to the front. -/
def reorder (p : Equiv.Perm (Fin d)) (Y : Arr ℝ (format d)) : Arr ℝ (format d) :=
  fun a => Y (fun i => a (p.symm i))

theorem reorder_sub (p : Equiv.Perm (Fin d)) (Y Z : Arr ℝ (format d)) :
    reorder p (Y - Z) = reorder p Y - reorder p Z := rfl

theorem reorder_sqF (p : Equiv.Perm (Fin d)) (Y : Arr ℝ (format d)) :
    sqF (reorder p Y) = sqF Y :=
  (p.arrowCongr (Equiv.refl (Fin 2))).sum_comp fun a => ‖Y a‖ ^ 2

theorem reorder_T (p : Equiv.Perm (Fin d)) (c : ℂ) : reorder p (T d c) = T d c := by
  funext a
  simp only [reorder, T, p.symm.prod_comp (fun i => v (a i))]

theorem reorder_decomp {Y : Arr ℝ (format d)} (p : Equiv.Perm (Fin d))
    {f : Fin k → Fin d → Fin 2 → ℝ} (h : ∀ a, Y a = ∑ j, ∏ i, f j i (a i)) :
    ∀ a, reorder p Y a = ∑ j, ∏ i, f j (p i) (a i) := by
  intro a
  rw [reorder, h]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Equiv.prod_comp p (fun i => f j i (a (p.symm i)))]
  exact Finset.prod_congr rfl fun i _ => by rw [Equiv.symm_apply_apply]

theorem reorder_rank {Y : Arr ℝ (format d)} (p : Equiv.Perm (Fin d)) (h : RankLE k Y) :
    RankLE k (reorder p Y) := by
  obtain ⟨s, hs, f, hf⟩ := h
  exact ⟨s, hs, fun j i => f j (p i), reorder_decomp p hf⟩

theorem reorder_border {Y : Arr ℝ (format d)} (p : Equiv.Perm (Fin d)) (h : BorderRankLE k Y) :
    BorderRankLE k (reorder p Y) := by
  intro η hη
  obtain ⟨X, hX, he⟩ := h η hη
  exact ⟨_, reorder_rank p hX, by rw [← reorder_sub, reorder_sqF]; exact he⟩

end FlatteningBorderRank.RealExample
end
end
