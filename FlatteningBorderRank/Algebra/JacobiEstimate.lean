module

public import FlatteningBorderRank.Algebra.JacobiBalance

/-! # Finite estimates for the balanced endpoint ratio

Only the weight at the first frequency is negative. Bounding this
one coefficient separately gives a two-sided estimate without needing
a uniform asymptotic expansion of every coefficient.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

variable {i m : ℕ}

def jacWeight (i : ℕ) : ℝ := 1 / (jacFreq i ^ 2 * (jacFreq i ^ 2 - 4))

def jacWeightSum (m : ℕ) : ℝ := ∑ i ∈ range m, jacWeight i

def jacTail (m : ℕ) : ℝ := 1 / (jacFreq m * (jacFreq m ^ 2 - 4))

def jacTerm (m i : ℕ) : ℝ := jacFreq i * jacC m (jacParam (jacA m)) i

theorem jacWeight_zero : jacWeight 0 = -1 / 3 := by norm_num [jacWeight, jacFreq]

theorem jacWeight_pos (hi : 1 ≤ i) : 0 < jacWeight i := by
  have h := jacFreq_pos i
  exact div_pos one_pos (mul_pos (pow_pos h _) (sub_pos.mpr (jacFreq_sq_gt hi)))

theorem jacTail_pos (hm : 1 ≤ m) : 0 < jacTail m :=
  div_pos one_pos (mul_pos (jacFreq_pos m) (sub_pos.mpr (jacFreq_sq_gt hm)))

theorem jacWeight_partial (i : ℕ) :
    jacWeight i = (1 / (jacFreq i ^ 2 - 4) - 1 / jacFreq i ^ 2) / 4 := by
  have h := jacFreq_sq_ne i
  have hf := jacFreq_pos i
  unfold jacWeight
  field_simp
  ring

theorem jacWeight_telescoping (m : ℕ) :
    ∑ i ∈ range m, 1 / (jacFreq i ^ 2 - 4) =
      -(1 / (jacFreq m - 2) + 1 / jacFreq m) / 4 := by
  induction m with
  | zero => norm_num [jacFreq]
  | succ m ih =>
    have h := jacFreq_pos m
    have hn : jacFreq m - 2 ≠ 0 := by
      intro he
      apply jacFreq_sq_ne m
      rw [sub_eq_zero.mp he]
      norm_num
    have hp : jacFreq m + 2 ≠ 0 := by positivity
    rw [sum_range_succ, ih, show jacFreq (m+1) = jacFreq m + 2 by
      unfold jacFreq; push_cast; ring, add_sub_cancel_right,
      show jacFreq m ^ 2 - 4 = (jacFreq m - 2) * (jacFreq m + 2) by ring]
    field_simp
    ring

theorem jacWeightSum_eq (m : ℕ) :
    jacWeightSum m = (-(1 / (jacFreq m - 2) + 1 / jacFreq m) / 4 -
      ∑ i ∈ range m, 1 / jacFreq i ^ 2) / 4 := by
  simp only [jacWeightSum, jacWeight_partial, ← sum_div, sum_sub_distrib, jacWeight_telescoping]

theorem jacWeightSum_le (hm : 1 ≤ m) : jacWeightSum m ≤ -1/4 := by
  have h : 1 ≤ ∑ i ∈ range m, 1 / jacFreq i ^ 2 := by
    have h₀ := single_le_sum (f := fun i => 1 / jacFreq i ^ 2)
      (fun i _ => by positivity) (mem_range.mpr (show 0 < m from hm))
    norm_num [show jacFreq 0 = 1 by norm_num [jacFreq]] at h₀
    simpa only [one_div] using h₀
  have h₁ : 0 < jacFreq m - 2 := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    unfold jacFreq
    linarith
  have h₂ := jacFreq_pos m
  rw [jacWeightSum_eq]
  linarith [one_div_pos.mpr h₁, one_div_pos.mpr h₂]

theorem jacTerm_sum (hm : 1 ≤ m) :
    (∑ i ∈ range m, jacTerm m i * jacWeight i) = -jacTail m := by
  have h := jacA_scalar hm
  rw [sum_range_succ, jacC_top] at h
  rw [jacTail, ← eq_neg_of_add_eq_zero_left h]
  exact sum_congr rfl fun i _ => by
    have h₁ := jacFreq_pos i
    have h₂ := jacFreq_sq_ne i
    unfold jacTerm jacWeight
    field_simp

theorem jacTerm_lower (hm : 1 ≤ m) (hi : i < m) :
    jacParam (jacA m) ≤ jacTerm m i := by
  have hu := (jacA_param_pos hm).le
  rw [jacTerm, jacC_rec _ hi]
  apply le_mul_of_one_le_right hu
  have h := single_le_sum (s := Ioc i m)
    (f := fun j => jacRatio m i j * jacC m (jacParam (jacA m)) j)
    (fun j hj => mul_nonneg (jacRatio_pos (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2).le
      (jacC_nonneg hu _ _)) (mem_Ioc.mpr ⟨hi, le_rfl⟩)
  rwa [jacRatio_top hi, jacC_top, mul_one] at h

theorem jacTerm_upper (hm : 1 ≤ m) (hi : i < m) : jacTerm m i ≤ jacTerm m 0 :=
  jacC_anti (jacA_param_pos hm).le (Nat.zero_le i) hi

theorem jacTerm_weighted_upper (hm : 1 ≤ m) :
    -jacTail m ≤ jacTerm m 0 * jacWeightSum m := by
  rw [← jacTerm_sum hm, jacWeightSum, mul_sum]
  apply sum_le_sum
  intro i hi
  rcases i.eq_zero_or_pos with rfl | h
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right (jacTerm_upper hm (mem_range.mp hi)) (jacWeight_pos h).le

theorem jacTerm_bound (hm : 1 ≤ m) : jacTerm m 0 ≤ 4 * jacTail m := by
  have h₀ := (jacA_param_pos hm).le.trans (jacTerm_lower hm hm)
  linarith [jacTerm_weighted_upper hm, mul_le_mul_of_nonneg_left (jacWeightSum_le hm) h₀]

theorem jacTerm_first (hm : 1 ≤ m) :
    jacTerm m 0 ≤ jacParam (jacA m) * (1 + m * jacTerm m 0) := by
  have hu := (jacA_param_pos hm).le
  have h₀ := hu.trans (jacTerm_lower hm hm)
  let f := fun j => jacRatio m 0 j * jacC m (jacParam (jacA m)) j
  have h : ∑ j ∈ (Ioc 0 m).erase m, f j ≤ ∑ _j ∈ range m, jacTerm m 0 := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => h₀))
    · intro j hj
      obtain ⟨hne, h⟩ := mem_erase.mp hj
      obtain ⟨h₁, h₂⟩ := mem_Ioc.mp h
      have hjm := h₂.lt_of_ne hne
      have hr : jacRatio m 0 j ≤ jacFreq j := by
        apply (jacRatio_le_one h₁ h₂).trans
        unfold jacFreq
        linarith [Nat.cast_nonneg (α := ℝ) j]
      exact le_trans (mul_le_mul_of_nonneg_right hr (jacC_nonneg hu m j)) (jacTerm_upper hm hjm)
    · intro j hj
      obtain ⟨hne, h⟩ := mem_erase.mp hj
      exact mem_range.mpr ((mem_Ioc.mp h).2.lt_of_ne hne)
  rw [sum_erase_eq_sub (mem_Ioc.mpr ⟨hm, le_rfl⟩), sum_const, card_range, nsmul_eq_mul] at h
  have hf : f m = 1 := by simp [f, jacRatio_top hm, jacC_top]
  rw [hf] at h
  conv_lhs => rw [jacTerm, jacC_rec _ hm]
  apply mul_le_mul_of_nonneg_left _ hu
  change ∑ j ∈ Ioc 0 m, f j ≤ _
  linarith

/-- Two-sided finite control of the reciprocal normalized parameter. -/
theorem jacTail_squeeze (hm : 1 ≤ m) :
    -jacWeightSum m ≤ jacTail m / jacParam (jacA m) ∧
    jacTail m / jacParam (jacA m) ≤ -jacWeightSum m + m * (4 * jacTail m) / 3 := by
  have hu := jacA_param_pos hm
  have hlo := jacTerm_weighted_upper hm
  have hhi : ∑ i ∈ (range m).erase 0, jacParam (jacA m) * jacWeight i ≤
      ∑ i ∈ (range m).erase 0, jacTerm m i * jacWeight i := by
    apply sum_le_sum
    intro i hi
    obtain ⟨h₁, h₂⟩ := mem_erase.mp hi
    exact mul_le_mul_of_nonneg_right (jacTerm_lower hm (mem_range.mp h₂))
      (jacWeight_pos (Nat.pos_of_ne_zero h₁)).le
  rw [sum_erase_eq_sub (mem_range.mpr hm), sum_erase_eq_sub (mem_range.mpr hm),
    jacWeight_zero, jacTerm_sum hm, ← mul_sum, ← jacWeightSum] at hhi
  constructor
  · apply (le_div_iff₀ hu).mpr
    have hn : jacWeightSum m ≤ 0 := by linarith [jacWeightSum_le hm]
    linarith [mul_le_mul_of_nonpos_right (jacTerm_lower hm hm) hn]
  · apply (div_le_iff₀ hu).mpr
    have h := mul_le_mul_of_nonneg_left (jacTerm_bound hm) (show 0 ≤ (m:ℝ) by positivity)
    linarith [jacTerm_first hm, mul_le_mul_of_nonneg_left h hu.le]

end FlatteningBorderRank.RealExample
