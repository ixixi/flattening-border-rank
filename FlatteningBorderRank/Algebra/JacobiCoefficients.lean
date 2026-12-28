module

public import FlatteningBorderRank.Algebra.JacobiDefs

/-! # Positivity and order in the triangular recursion -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

variable {i j l m : ℕ} {u v : ℝ}

theorem jacFreq_sq_strict : StrictMono (fun i => jacFreq i ^ 2) :=
  fun i _ h => pow_lt_pow_left₀ (jacFreq_strict h) (jacFreq_pos i).le (by decide)

theorem jacRatio_pos (hij : i < j) (hjm : j ≤ m) : 0 < jacRatio m i j :=
  div_pos (sub_pos.mpr (jacFreq_sq_strict hij)) (sub_pos.mpr (jacFreq_sq_strict (hij.trans_le hjm)))

theorem jacRatio_top (hi : i < m) : jacRatio m i m = 1 :=
  div_self (sub_pos.mpr (jacFreq_sq_strict hi)).ne'

theorem jacRatio_le_one (hij : i < j) (hjm : j ≤ m) : jacRatio m i j ≤ 1 := by
  apply (div_le_one (sub_pos.mpr (jacFreq_sq_strict (hij.trans_le hjm)))).mpr
  exact sub_le_sub (jacFreq_sq_strict.monotone hjm) le_rfl

theorem jacRatio_anti (hij : i ≤ j) (hjl : j < l) (hlm : l ≤ m) :
    jacRatio m j l ≤ jacRatio m i l := by
  apply (div_le_div_iff₀ (sub_pos.mpr (jacFreq_sq_strict (hjl.trans_le hlm)))
    (sub_pos.mpr (jacFreq_sq_strict (hij.trans_lt (hjl.trans_le hlm))))).mpr
  have h : jacFreq i ^ 2 ≤ jacFreq j ^ 2 := jacFreq_sq_strict.monotone hij
  have g : jacFreq l ^ 2 ≤ jacFreq m ^ 2 := jacFreq_sq_strict.monotone hlm
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]

theorem jacC_rec (u : ℝ) (hi : i < m) :
    jacFreq i * jacC m u i = u * ∑ j ∈ Ioc i m, jacRatio m i j * jacC m u j := by
  have h : {j ∈ range (m+1) | i < j} = Ioc i m := by
    ext
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [jacC.eq_1 m u i, ite_eq_left hi, ← sum_filter, h, mul_div_cancel₀ _ (jacFreq_pos i).ne']

theorem jacC_zero (hi : i < m) : jacC m 0 i = 0 := by
  rw [jacC, ite_eq_left hi, zero_mul, zero_div]

theorem jacC_nonneg (hu : 0 ≤ u) (m i : ℕ) : 0 ≤ jacC m u i := by
  induction i using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨m, fun i hi => ?_⟩
    rw [jacC, ite_eq_right (by omega), ite_eq_right hi.ne']
  | step i ih =>
    by_cases hi : i < m
    · apply nonneg_of_mul_nonneg_right _ (jacFreq_pos i)
      rw [jacC_rec _ hi]
      exact mul_nonneg hu <| sum_nonneg fun j hj => by
        obtain ⟨h, g⟩ := mem_Ioc.mp hj
        exact mul_nonneg (jacRatio_pos h g).le (ih j h)
    · rw [jacC, ite_eq_right hi]
      split <;> norm_num

theorem jacC_continuous (m i : ℕ) : Continuous fun u => jacC m u i := by
  induction i using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨m, fun i hi => ?_⟩
    simp only [jacC.eq_1 m _ i, ite_eq_right (show ¬ i < m by omega), ite_eq_right hi.ne']
    exact continuous_const
  | step i ih =>
    by_cases hi : i < m
    · simp only [jacC.eq_1 m _ i, ite_eq_left hi]
      refine (continuous_id.mul (continuous_finsetSum _ fun j _ => ?_)).div_const _
      by_cases h : i < j
      · simp only [ite_eq_left h]
        exact continuous_const.mul (ih j h)
      · simp only [ite_eq_right h]
        exact continuous_const
    · simp only [jacC.eq_1 m _ i, ite_eq_right hi]
      exact continuous_const

theorem jacC_diff_rec (u v : ℝ) (hi : i < m) :
    jacFreq i * (jacC m v i - jacC m u i) =
      ∑ j ∈ Ioc i m, jacRatio m i j * (v*jacC m v j - u*jacC m u j) := by
  rw [mul_sub, jacC_rec _ hi, jacC_rec _ hi, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem jacC_mul_mono (hu : 0 ≤ u) (huv : u ≤ v) (m i : ℕ) :
    u*jacC m u i ≤ v*jacC m v i := by
  induction i using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨m, fun i hi => ?_⟩
    simp only [jacC.eq_1 m _ i, ite_eq_right (show ¬ i < m by omega), ite_eq_right hi.ne']
    simp
  | step i ih =>
    refine mul_le_mul huv ?_ (jacC_nonneg hu _ _) (hu.trans huv)
    by_cases hi : i < m
    · apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (jacFreq_pos i)
      rw [jacC_diff_rec _ _ hi]
      exact sum_nonneg fun j hj => by
        obtain ⟨h, g⟩ := mem_Ioc.mp hj
        exact mul_nonneg (jacRatio_pos h g).le (sub_nonneg.mpr <| ih j h)
    · rw [jacC.eq_1 m u i, jacC.eq_1 m v i, ite_eq_right hi, ite_eq_right hi]

theorem jacC_lt (hu : 0 ≤ u) (huv : u < v) (hi : i < m) : jacC m u i < jacC m v i := by
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (jacFreq_pos i).le
  rw [jacC_diff_rec _ _ hi]
  apply sum_pos'
  · intro j hj
    obtain ⟨h, g⟩ := mem_Ioc.mp hj
    exact mul_nonneg (jacRatio_pos h g).le (sub_nonneg.mpr <| jacC_mul_mono hu huv.le m j)
  · refine ⟨m, mem_Ioc.mpr ⟨hi, le_rfl⟩, ?_⟩
    rw [jacRatio_top hi, jacC_top, jacC_top, mul_one, mul_one, one_mul]
    exact sub_pos.mpr huv

theorem jacC_diff_anti (hu : 0 ≤ u) (huv : u ≤ v) (hij : i ≤ j) (hj : j < m) :
    jacFreq j * (jacC m v j - jacC m u j) ≤ jacFreq i * (jacC m v i - jacC m u i) := by
  rw [jacC_diff_rec _ _ hj, jacC_diff_rec _ _ (hij.trans_lt hj)]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc hij le_rfl) ?_)
  · intro l hl
    obtain ⟨h, g⟩ := mem_Ioc.mp hl
    exact mul_le_mul_of_nonneg_right (jacRatio_anti hij h g)
      (sub_nonneg.mpr <| jacC_mul_mono hu huv m l)
  · intro l hl _
    obtain ⟨h, g⟩ := mem_Ioc.mp hl
    exact mul_nonneg (jacRatio_pos h g).le (sub_nonneg.mpr <| jacC_mul_mono hu huv m l)

theorem jacC_diff_strict (hu : 0 ≤ u) (huv : u < v) (hij : i < j) (hj : j ≤ m) :
    jacC m v j - jacC m u j < jacC m v i - jacC m u i := by
  have hi := sub_pos.mpr (jacC_lt hu huv (hij.trans_le hj))
  rcases hj.eq_or_lt with rfl | hj
  · rwa [jacC_top, jacC_top, sub_self]
  apply lt_of_mul_lt_mul_left _ (jacFreq_pos j).le
  exact (jacC_diff_anti hu huv.le hij.le hj).trans_lt (mul_lt_mul_of_pos_right (jacFreq_strict hij) hi)

theorem jacC_anti (hu : 0 ≤ u) (hij : i ≤ j) (hj : j < m) :
    jacFreq j * jacC m u j ≤ jacFreq i * jacC m u i := by
  simpa only [jacC_zero hj, jacC_zero (hij.trans_lt hj), sub_zero] using
    jacC_diff_anti (le_refl 0) hu hij hj

end FlatteningBorderRank.RealExample
