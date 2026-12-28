module

public import FlatteningBorderRank.Algebra.JacobiExpansion

/-! # Pointwise comparison through positive partial sums -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

variable {a b x : ℝ} {m : ℕ}

theorem jacParam_nonneg (ha : a ∈ Set.Icc 0 (1/2)) : 0 ≤ jacParam a := by
  unfold jacParam
  nlinarith [ha.1, ha.2]

theorem jacParam_strict : StrictAntiOn jacParam (Set.Icc 0 (1/2)) := by
  intro a ha b _ hab
  unfold jacParam
  nlinarith [pow_lt_pow_left₀ hab ha.1 (by decide : 2 ≠ 0)]

theorem jacF_one_pos (m : ℕ) (ha : a ∈ Set.Icc 0 (1/2)) : 0 < eval 1 (jacF m a) := by
  apply pos_of_mul_pos_right _ (show 0 ≤ (2:ℝ)^(2*m) by positivity)
  rw [jacF_one]
  apply sum_pos'
  · exact fun i _ => mul_nonneg (jacFreq_pos i).le (jacC_nonneg (jacParam_nonneg ha) _ _)
  · refine ⟨m, mem_range.mpr (by omega), ?_⟩
    rw [jacC_top, mul_one]
    exact jacFreq_pos _

/-- A telescoping identity for even Chebyshev polynomials. -/
theorem jacU_partial (r : ℕ) :
    2*(1-X^2)*(∑ i ∈ range r, jacU i) = 1 - Chebyshev.T ℝ (2*(r:ℤ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, mul_add, ih, jacU, mul_assoc, Chebyshev.one_sub_X_sq_mul_U_eq_pol_in_T,
      show 2*((r+1:ℕ):ℤ) = 2*(r:ℤ)+2 by omega, Chebyshev.T_add_two]
    ring

theorem jacU_partial_nonneg (hx : x ∈ Set.Ioo (-1) 1) (r : ℕ) :
    0 ≤ ∑ i ∈ range r, eval x (jacU i) := by
  have h := congrArg (eval x) (jacU_partial r)
  simp only [eval_mul, eval_ofNat, eval_sub, eval_pow, eval_X, eval_one, eval_finsetSum] at h
  have hx' : x^2 < 1 := by nlinarith [hx.1, hx.2]
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(1-x^2) by linarith)
  rw [h]
  apply sub_nonneg.mpr
  rw [← Real.cos_arccos hx.1.le hx.2.le, Chebyshev.T_real_cos]
  exact Real.cos_le_one _

/-- The difference coefficients decrease strictly to zero. The first partial
sum is exactly 1, so summation by parts gives strict positivity. -/
theorem jacU_weighted_pos (hm : 1 ≤ m) (hx : x ∈ Set.Ioo (-1) 1)
    (d : ℕ → ℝ) (hd : d m = 0) (hs : ∀ i < m, d (i+1) < d i) :
    0 < ∑ i ∈ range (m+1), d i * eval x (jacU i) := by
  have h := sum_range_by_parts d (fun i => eval x (jacU i)) (m+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel, hd, zero_mul, zero_sub] at h
  rw [h, neg_pos]
  apply sum_neg'
  · intro i hi
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr <| (hs i (mem_range.mp hi)).le)
      (jacU_partial_nonneg hx _)
  · refine ⟨0, mem_range.mpr hm, ?_⟩
    simpa [jacU] using sub_neg.mpr (hs 0 hm)

theorem jacF_antitone (hm : 1 ≤ m) (hx : x ∈ Set.Ioo (-1) 1) :
    StrictAntiOn (fun a => eval x (jacF m a)) (Set.Icc 0 (1/2)) := by
  intro a ha b hb hab
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)^(2*m) by positivity)
  rw [jacF_eval, jacF_eval, ← sub_pos, ← sum_sub_distrib]
  simp only [← sub_mul]
  exact jacU_weighted_pos hm hx (fun i => jacC m (jacParam a) i - jacC m (jacParam b) i)
    (by rw [jacC_top, jacC_top, sub_self])
    (fun i hi => jacC_diff_strict (jacParam_nonneg hb) (jacParam_strict ha hb hab) (by omega) hi)

theorem jacH_strict (hm : 1 ≤ m) (hx : x ∈ Set.Ioo (-1) 1) :
    StrictMonoOn (fun a => eval x (jacH m a)) (Set.Icc 0 (1/2)) := by
  intro a ha b hb hab
  simp only [jacH, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  exact mul_lt_mul_of_neg_left (jacF_antitone hm hx ha hb hab) (by nlinarith [hx.1, hx.2])

theorem jacH_mono (hm : 1 ≤ m) (hx : x ∈ Set.Icc (-1) 1) :
    MonotoneOn (fun a => eval x (jacH m a)) (Set.Icc 0 (1/2)) := by
  rcases hx.1.eq_or_lt with rfl | hl
  · intro a _ b _ _
    simp [jacH]
  rcases hx.2.eq_or_lt with rfl | hr
  · intro a _ b _ _
    simp [jacH]
  exact (jacH_strict hm ⟨hl, hr⟩).monotoneOn

end FlatteningBorderRank.RealExample
