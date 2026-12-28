module

public import FlatteningBorderRank.Algebra.CapPairExact

/-! # The boundary case of two terms in order two -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Real

theorem pairGap_matrix (A θ : ℝ) : pairGap 2 A θ = 2*(1-A*sin θ)^2 := by
  rw [pairGap, Nat.cast_ofNat, cos_sq', mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem gap_pair_matrix {c : ℂ} {A : ℝ} (hc : c ≠ 0) (hA : 0 ≤ A) :
    gap 2 2 c A = 2*(1-min A 1)^2 := by
  let m := min A 1
  have hm : 0 ≤ m := le_min hA zero_le_one
  have hv : m * ‖c‖ ∈ Set.Icc 0 (A * ‖c‖) :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)⟩
  apply le_antisymm
  · have h := (gap_le_symGap 2 2 c hA).trans (pairUpper (by decide) hA c hv hv (π/2))
    rw [pairGap_eq (by decide) hc hm (by positivity) (by push_cast; linarith), pairGap_matrix,
      sin_pi_div_two, mul_one] at h
    exact h
  obtain ⟨w,v,hw,he⟩ := gap_attained 2 2 c hA
  rcases le_total A 1 with h|h
  · obtain ⟨θ,hθ,hp,hg,_⟩ := pairMinimum le_rfl hc hA hw he
    rw [min_eq_left h,hg, gap_small_saturation le_rfl hc h hw he 0,
      gap_small_saturation le_rfl hc h hw he 1, pairGap_eq le_rfl hc hA hθ hp, pairGap_matrix]
    have hx : A * sin θ ≤ A := mul_le_of_le_one_right hA (sin_le_one _)
    gcongr
  · rw [min_eq_right h, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, ← he, gapError,
      binTail_vanish le_rfl, sub_zero]
    exact div_nonneg (sqF_nonneg _) (Complex.normSq_nonneg _)

end FlatteningBorderRank.RealExample
end
end
