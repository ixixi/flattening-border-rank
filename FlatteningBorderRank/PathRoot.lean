module

public import FlatteningBorderRank.PathMatrix

/-! # A complex structure from a real operator without a real eigenvalue -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Polynomial

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)} {i : Fin d}
    {T : Choices m (Module.End ℝ V)}
local notation "E" => Module.End ℝ V

theorem Away.poly {A : E} (ha : Away s T i A) (p : ℝ[X]) :
    Away s T i (aeval A p) := by
  intro j hj e b
  induction p using Polynomial.induction_on' with
  | add p q h k => rw [map_add]; exact h.add_left k
  | monomial n t =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact (show Commute (algebraMap ℝ E t) (T j b) from Algebra.commutes t _).mul_left ((ha j hj e b).pow_left n)

/-- Correct an approximate square root of minus one in the nilpotent ideal. -/
theorem Away.correct {A : E} (ha : Away s T i A) (n : ℕ) (h : (A^2 + 1)^(n+1) = 0) :
    ∃ J : E, Away s T i J ∧ J^2 + 1 = 0 := by
  induction n generalizing A with
  | zero => exact ⟨A,ha,by simpa using h⟩
  | succ n ih =>
    let p : ℝ[X] := C (1/2 : ℝ) * X * (3 + X^2)
    let q : ℝ[X] := C (1/4 : ℝ) * (4 + X^2)
    have he : p^2 + 1 = (X^2 + 1)^2 * q := by
      dsimp [p,q]
      have h₁ : (C (1/2 : ℝ) : ℝ[X]) ^ 2 = C (1/4 : ℝ) := by
        rw [← map_pow]; norm_num
      have h₂ : (C (1/4 : ℝ) : ℝ[X]) * 4 = 1 := by
        rw [← map_ofNat C 4, ← map_mul]; norm_num
      linear_combination (X^2 * (3 + X^2)^2) * h₁ - h₂
    refine ih (ha.poly p) ?_
    have hp : (aeval A p)^2 + 1 = aeval A (p^2+1) := by simp
    rw [hp,he,← map_pow,mul_pow,← pow_mul]
    · simp only [map_mul,map_pow,map_add,aeval_X,map_one]
      rw [pow_eq_zero_of_le (show n+1+1 ≤ 2*(n+1) by omega) h, zero_mul]

variable [FiniteDimensional ℝ V] [Nontrivial V]

omit [Nontrivial V] in
theorem singular_factor (A : E) (p : ℝ[X]) (hd : p ∣ minpoly ℝ A) (hp : ¬ IsUnit p) :
    ¬ IsUnit (aeval A p) := by
  intro hu
  obtain ⟨g,hg⟩ := hd
  have he := minpoly.aeval ℝ A
  rw [hg,map_mul] at he
  have hv : aeval A g = (0 : E) := hu.mul_right_inj.mp (by rw [he,mul_zero])
  obtain ⟨t,ht⟩ := minpoly.dvd ℝ A hv
  have hn : minpoly ℝ A ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  apply hp
  refine isUnit_of_dvd_one ⟨t, mul_left_cancel₀ hn ?_⟩
  calc
    _ = minpoly ℝ A := mul_one _
    _ = p * g := hg
    _ = _ := by rw [ht]; ring

theorem complex_structure (hl : LocalAt s T i) {A : E} (ha : Away s T i A)
    (he : ∀ t : ℝ, IsUnit (A - t • 1)) : ∃ J : E, Away s T i J ∧ J^2 + 1 = 0 := by
  have hi : IsIntegral ℝ A := Algebra.IsIntegral.isIntegral A
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (minpoly ℝ A) (minpoly.degree_pos hi).ne'
  have hne : z.im ≠ 0 := by
    intro h
    have hr : (algebraMap ℝ ℂ) z.re = z := by apply Complex.ext <;> simp [h]
    have hd : (X - C z.re) ∣ minpoly ℝ A := by
      rw [dvd_iff_isRoot,IsRoot.def]
      have e := aeval_algebraMap_apply ℂ z.re (minpoly ℝ A)
      rw [hr,hz,coe_aeval_eq_eval] at e
      exact (algebraMap ℝ ℂ).injective (by rw [map_zero,e])
    exact singular_factor A _ hd (not_isUnit_X_sub_C _) (by
      rw [map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
      exact he z.re)
  let p : ℝ[X] := C z.im⁻¹ * (X - C z.re)
  let q : ℝ[X] := X^2 - C (2*z.re) * X + C (‖z‖^2)
  have heq : p^2 + 1 = C (z.im⁻¹ ^ 2) * q := by
    have hh : (C z.im⁻¹ : ℝ[X]) * C z.im = 1 := by
      rw [← map_mul,inv_mul_cancel₀ hne,map_one]
    dsimp [p,q]
    rw [Complex.sq_norm,Complex.normSq_apply,map_add,map_mul,map_mul,map_mul,map_ofNat,map_pow]
    linear_combination -(C z.im⁻¹ * C z.im + 1) * hh
  have hq : ¬ IsUnit q := by
    have hz' : aeval z q = 0 := by
      dsimp [q]
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [map_add,map_sub,map_pow,map_mul,aeval_X,aeval_C]
      apply Complex.ext <;> simp [pow_two] <;> ring
    exact fun h => not_isUnit_zero (hz' ▸ h.map (aeval z) : IsUnit (0 : ℂ))
  have hn := singular_factor A q (quadratic_dvd_of_aeval_eq_zero_im_ne_zero _ hz hne) hq
  have hnil := hl _ (ha.poly (p^2+1)) (fun h => hn (IsUnit.mul_iff.mp
    (show IsUnit (aeval A (C (z.im⁻¹ ^ 2)) * aeval A q) by rw [← map_mul,← heq]; exact h)).2)
  obtain ⟨n,hnil⟩ := hnil
  rw [map_add,map_pow,map_one] at hnil
  exact (ha.poly p).correct n (by rw [pow_succ,hnil,zero_mul])

end FlatteningBorderRank.Paths
