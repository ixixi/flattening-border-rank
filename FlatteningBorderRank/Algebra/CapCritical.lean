module

public import FlatteningBorderRank.Algebra.CapSupport

/-! # Regularity at the normalized minimizer -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

open CapOpt
variable {k d : ℕ}

/-- A supporting quadratic in every node direction. The node certificate
cancels the linear term exactly. -/
theorem capLag_support (hk : 2 ≤ k) (hkd : k < d) {η : Fin k → ℝ}
    (ha : ∀ i, if capActive i then 0 < η i else η i = 0)
    (hs : ∀ i, nodeSlope (optNodes k) η i = 2 * ↑(d.choose (k+1)) * optNodes k i)
    (h : Fin k → ℝ) :
    let f := lag (capL d k) (capG d k) (0,η)
    fderiv ℝ f (optNodes k,0) (h,0) = 0 ∧
    2 * (↑(d.choose (k+1)) * ∑ i, h i ^2) ≤ curv f (optNodes k,0) (h,0) := by
  have hi := (nodeSet_strict (optNodes_mem hk)).injective
  have hf := lag_analytic (p := ((0:ℝ),η)) (a := ((optNodes k,0) : CapVars k))
    (L := capL d k) (G := capG d k) (capL_analytic d _ hi (by simp))
    (capG_analytic d _ hi (by simp))
  apply support hf.curry_right
  filter_upwards [capStrict_line hk h] with s ht
  have hz : ((optNodes k,0) : CapVars k) + s • (h,0) = (optNodes k + s • h,0) := by
    ext <;> simp
  have he : (∑ i, η i * capG d k 0 (optNodes k,0) i) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hu : capActive i
    · rw [(capG_base hk d i).1 hu, mul_zero]
    · rw [show η i = 0 by simpa [hu] using ha i, zero_mul]
  have hsum : (∑ i, η i * capG d k 0 (optNodes k + s • h,0) i) ≤
      s * ∑ i, nodeSlope (optNodes k) η i * h i := by
    rw [← nodeSlope_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm s]
    by_cases hu : capActive i
    · exact mul_le_mul_of_nonneg_left (capG_support hk d hu h ht)
        (le_of_lt (by simpa [hu] using ha i))
    · rw [show η i = 0 by simpa [hu] using ha i, zero_mul, zero_mul]
  rw [hz]
  simp only [lag, capL_zero hk hkd hi, capL_zero hk hkd ht.injective, he, sub_zero,
    mul_zero, add_zero]
  apply le_trans _ (sub_le_sub_left hsum _)
  apply le_of_eq
  simp only [hs, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem capRegularity (hk : 2 ≤ k) (hkd : k < d) :
    ∃ μ : CapRow k → ℝ,
      (∀ i, if capActive i then 0 < capLift μ i else capLift μ i = 0) ∧
      (∀ i, nodeSlope (optNodes k) (capLift μ) i =
        2 * ↑(d.choose (k+1)) * optNodes k i) ∧
      Regular (capQ d k) (capL d k) (capRows d k) (optNodes k,0) μ := by
  have hM : (0:ℝ) < ↑(d.choose (k+1)) := by exact_mod_cast Nat.choose_pos hkd
  obtain ⟨η,ha,h₂,hs⟩ := capMultipliers hk hM
  let μ := fun j : CapRow k => η j.val
  have he : capLift μ = η := capLift_restrict
    (fun i h => by simpa [h] using ha i) h₂
  have hi := (nodeSet_strict (optNodes_mem hk)).injective
  refine ⟨μ, he.symm ▸ ha, ?_, capQ_analytic d, capL_analytic d _ hi (by simp),
    capRows_analytic hk d, capRows_base hk d, ?_, capRows_independent hk d,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]; exact hs
  · intro j
    exact (ite_eq_left j.property.1).mp (ha j.val)
  · intro x y
    rw [(capQ_grad d _ _).1]
    simp
  · apply ContinuousLinearMap.ext
    intro h
    rw [(capQ_grad d _ _).1]
    simp
  · intro x u
    exact le_trans (mul_nonneg (by norm_num) (capQ_nonneg d u)) (capQ_grad d x u).2
  · intro u hu
    exact lt_of_lt_of_le (mul_pos two_pos (capQ_pos hk hkd hu)) (capQ_grad d _ _).2
  · intro h
    rw [cap_lag_eq, he]
    exact (capLag_support hk hkd ha hs h).1
  · intro h hn
    rw [cap_lag_eq, he]
    apply lt_of_lt_of_le _ (capLag_support hk hkd ha hs h).2
    obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
      by_contra! he
      exact hn (funext he)
    exact mul_pos two_pos (mul_pos hM (sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩))

end FlatteningBorderRank.RealExample
end
end
