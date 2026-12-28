module

public import FlatteningBorderRank.Algebra.GapMatch

/-! # A continuous lower estimate after completing the square -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {A t : ℝ}
  {w : Fin k → ℝ} {v : Fin k → Fin d → Circle} {u : Fin d → Circle}
  {b : Fin k → ℝ} {x : Fin k → Fin d → ℝ}

/-- The leading cross terms above weight k and a penalty for the weight-k
moment. No denominator vanishes when the scale goes to zero. -/
def gapEstimate (c : ℂ) (t : ℝ) (u : Fin d → Circle) (b : Fin k → ℝ)
    (x : Fin k → Fin d → ℝ) : ℝ :=
  -(∑ S : Finset (Fin d), if k < S.card then
    2 * gapPhase c u S.card * t ^ (S.card - (k+1)) * mixedMoment b x S else 0) -
    2 * (∑ S : Finset (Fin d), if S.card = k then mixedMoment b x S else 0) ^ 2

theorem GapChart.lower_coord (h : GapChart c A t w v u b x) (ht : 0 < t)
    {S : Finset (Fin d)} (hs : S.card < k) :
    mixedMoment b x S =
      t ^ (k-1-S.card) * gapCoord c u (weightedSum w v) S := by
  apply mul_left_cancel₀ (pow_ne_zero S.card ht.ne')
  rw [← h.1, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]

theorem GapChart.upper_coord (h : GapChart c A t w v u b x) (ht : 0 < t)
    {S : Finset (Fin d)} (hs : k ≤ S.card) :
    gapCoord c u (weightedSum w v) S =
      t ^ (S.card - (k-1)) * mixedMoment b x S := by
  apply mul_left_cancel₀ (pow_ne_zero (k-1) ht.ne')
  rw [h.1, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]

theorem GapChart.cross (h : GapChart c A t w v u b x) (ht : 0 < t) (hk : 0 < k) :
    -(2 * gapPhase c u k * t) *
        (∑ S : Finset (Fin d), if S.card = k then mixedMoment b x S else 0) -
      t ^ 2 * (∑ S : Finset (Fin d), if k < S.card then
        2 * gapPhase c u S.card * t ^ (S.card - (k+1)) * mixedMoment b x S else 0) ≤
      ∑ S ∈ univ.filter (fun S : Finset (Fin d) => k ≤ S.card),
        (gapCoord c u (weightedSum w v) S ^ 2 -
          2 * gapPhase c u S.card * gapCoord c u (weightedSum w v) S) := by
  rw [sum_filter, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  rcases lt_trichotomy S.card k with hs | hs | hs
  · simp [hs.ne, hs.not_gt, hs.not_ge]
  · rw [ite_eq_left hs, ite_eq_right hs.not_gt, ite_eq_left hs.ge, h.upper_coord ht hs.ge,
      hs, show k - (k-1) = 1 by omega, pow_one]
    linarith only [sq_nonneg (t * mixedMoment b x S)]
  · rw [ite_eq_right hs.ne', ite_eq_left hs, ite_eq_left hs.le, h.upper_coord ht hs.le,
      show S.card - (k-1) = 2 + (S.card - (k+1)) by omega, pow_add]
    linarith only [sq_nonneg (t ^ 2 * t ^ (S.card - (k+1)) * mixedMoment b x S)]

/-- One estimate controls the full low-degree discrepancy, phase and
asymptotic excess, also when the frame varies. -/
theorem GapChart.estimate (h : GapChart c A t w v u b x) (ht : 0 < t)
    (hk : 0 < k) (hkd : k < d) (hc : c ≠ 0) :
    (∑ S ∈ univ.filter (fun S : Finset (Fin d) => S.card < k),
      (gapCoord c u (weightedSum w v) S - gapPhase c u S.card) ^ 2) +
      gapPhase c u k ^ 2 / 2 + t ^ 2 * gapEstimate c t u b x ≤
      gapError c k (weightedSum w v) := by
  rw [gapError_expansion (by omega) hk hc u, gapEstimate]
  have hg : (1 : ℝ) ≤ (d-1).choose (k-1) := by
    exact_mod_cast Nat.choose_pos (show k-1 ≤ d-1 by omega)
  have hp := le_mul_of_one_le_left (sq_nonneg (gapPhase c u k)) hg
  have hn := sq_nonneg (gapPhase c u k - 2 * t *
    (∑ S : Finset (Fin d), if S.card = k then mixedMoment b x S else 0))
  linarith only [hp, hn, h.cross ht hk]

theorem GapChart.estimate_le (h : GapChart c A t w v u b x) (ht : 0 < t)
    (hk : 0 < k) (hkd : k < d) (hc : c ≠ 0) :
    gapEstimate c t u b x ≤ gapError c k (weightedSum w v) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (le_add_of_nonneg_left ?_) (h.estimate ht hk hkd hc)
  exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem gapEstimate_zero (hk : 2 ≤ k) {y : Fin k → ℝ}
    (hy : ∑ j, y j = 0) (hp : ∀ j, 1 ≤ |nodeDen y j|)
    (hx : ∀ j i, x j i = y j) (hb : ∀ j, b j = gapPhase c u (k-1) * (nodeDen y j)⁻¹)
    (hs : |gapPhase c u (k-1)| = 1) :
    gapEstimate c 0 u b x = ↑(d.choose (k+1)) * ∑ j, y j ^ 2 := by
  let σ := gapPhase c u (k-1)
  have hs' : σ ^ 2 = 1 := by rw [← sq_abs, show |σ| = 1 from hs, one_pow]
  have hs2 : gapPhase c u (k+1) = -σ := by
    rw [show k+1 = k-1+2 by omega, gapPhase_two]
  have hm (S : Finset (Fin d)) : mixedMoment b x S =
      σ * ∑ j, (nodeDen y j)⁻¹ * y j ^ S.card := by
    simp only [mixedMoment, hx, hb, prod_const, mul_sum, mul_assoc, σ]
  have hz (S : Finset (Fin d)) :
      (if S.card = k then mixedMoment b x S else 0) = 0 := by
    split
    next h => rw [hm, h, nodeMoment_k hk (node_injective hp) hy, mul_zero]
    next => rfl
  have he (S : Finset (Fin d)) :
      (if k < S.card then 2 * gapPhase c u S.card *
        (0 : ℝ) ^ (S.card - (k+1)) * mixedMoment b x S else 0) =
      if S.card = k+1 then -(∑ j, y j ^ 2) else 0 := by
    by_cases h : S.card = k+1
    · rw [ite_eq_left (show k < S.card by omega), ite_eq_left h, hm, h,
        nodeMoment_succ hk (node_injective hp) hy, hs2, Nat.sub_self, pow_zero]
      linear_combination -(∑ j, y j ^ 2) * hs'
    rw [ite_eq_right h]
    split
    · rw [zero_pow (show S.card - (k+1) ≠ 0 by omega), mul_zero, zero_mul]
    · rfl
  simp only [gapEstimate, he, hz, sum_const_zero, gap_sum_choose]
  ring

@[fun_prop] theorem gapPhase_cont (c : ℂ) (m : ℕ) :
    Continuous (fun u : Fin d → Circle => gapPhase c u m) := by
  unfold gapPhase
  fun_prop

@[fun_prop] theorem mixedMoment_cont (S : Finset (Fin d)) :
    Continuous (fun z : (Fin k → ℝ) × (Fin k → Fin d → ℝ) => mixedMoment z.1 z.2 S) := by
  unfold mixedMoment
  fun_prop

theorem gapEstimate_cont (c : ℂ) :
    Continuous (fun z : ℝ × (Fin d → Circle) × (Fin k → ℝ) × (Fin k → Fin d → ℝ) =>
      gapEstimate c z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold gapEstimate mixedMoment
  refine Continuous.sub (Continuous.neg (continuous_finsetSum _ fun S _ => ?_))
    (Continuous.const_mul (Continuous.pow (continuous_finsetSum _ fun S _ => ?_) _) _)
  all_goals split <;> fun_prop

end FlatteningBorderRank.RealExample
end
end
