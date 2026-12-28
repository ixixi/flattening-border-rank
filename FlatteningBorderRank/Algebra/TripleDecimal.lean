module

public import FlatteningBorderRank.Algebra.TripleSublinear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Convex.Deriv

/-! # A rational enclosure by a single tangent to cosine -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real Set

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem tripleSample :
    0.8799247656439081895 < cos 0.4950925 ∧ cos 0.4950925 < 0.8799247656439081896 ∧
    0.4751130463442497910 < sin 0.4950925 ∧ sin 0.4950925 < 0.4751130463442497911 := by
  have h : |(0.4950925:ℝ)| ≤ 1 := by norm_num
  have hc := abs_le.mp (abs_cos_sub_sum_range_le h 9)
  have hs := abs_le.mp (abs_sin_sub_sum_range_le h 9)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hc hs
  constructor
  · linarith only [hc.1]
  constructor
  · linarith only [hc.2]
  constructor
  · linarith only [hs.1]
  · linarith only [hs.2]

theorem tripleTangent {t : ℝ} (ht : π/3 ≤ t) (hp : t ≤ 2*π/3) :
    cos (t-2*π/3) ≤ cos 0.4950925 + sin 0.4950925 * (t-(2*π/3-0.4950925)) := by
  let r : ℝ := 0.4950925
  let s := 2*π/3 - t
  have hc := strictConcaveOn_cos_Icc.concaveOn
  have hr : r ∈ Icc (-(π/2)) (π/2) := by dsimp [r]; constructor <;> linarith [pi_gt_d4]
  have hs : s ∈ Icc (-(π/2)) (π/2) := by dsimp [s]; constructor <;> linarith [pi_pos]
  rw [← cos_neg,neg_sub]
  change cos s ≤ cos r + sin r * (t-(2*π/3-r))
  rw [show t-(2*π/3-r) = r-s by dsimp [s]; ring]
  rcases lt_trichotomy r s with h|h|h
  · have e := hc.slope_le_of_hasDerivAt hr hs h (hasDerivAt_cos r)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at e
    linarith
  · rw [h,sub_self,mul_zero,add_zero]
  · have e := hc.le_slope_of_hasDerivAt hs hr h (hasDerivAt_cos r)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at e
    linarith

theorem tripleDecimal :
    0.19805009405654215 < tripleCritical ∧ tripleCritical < 0.19805009405654216 := by
  obtain ⟨hc,hc',hs,hs'⟩ := tripleSample
  let b := 2*π/3-0.4950925
  have hb : π/3 ≤ b := by dsimp [b]; linarith [pi_gt_d20]
  have hb' : b ≤ 2*π/3 := by dsimp [b]; linarith
  have h : 0 < b := by linarith [pi_pos]
  constructor
  · refine lt_of_lt_of_le ?_ (triplePeak.2 ⟨b,⟨hb,hb'⟩,rfl⟩)
    rw [tripleRatio,lt_div_iff₀ (by positivity)]
    have ht := tripleTriangle_cos b
    rw [show b-2*π/3 = -0.4950925 by dsimp [b];ring, cos_neg] at ht
    have e : b ≤ 1.5993026023931954924 := by dsimp [b];linarith [pi_lt_d20]
    linarith only [pow_le_pow_left₀ h.le e 2,ht,hc]
  · obtain ⟨t,⟨ht,hp⟩,he⟩ := triplePeak.1
    have h₁ : 0 < t := by linarith [pi_pos]
    have h₂ : 1.5993026023931954923 ≤ b := by dsimp [b];linarith [pi_gt_d20]
    have hg : cos (t-2*π/3) ≤ cos 0.4950925 + sin 0.4950925 * (t-b) := tripleTangent ht hp
    have h₃ := mul_le_mul (le_of_lt hs) h₂ (by norm_num) (by linarith)
    have h₄ := mul_le_mul_of_nonneg_right (le_of_lt hs') h₁.le
    rw [← he,tripleRatio,div_lt_iff₀ (by positivity)]
    linarith only [tripleTriangle_cos t,hg,h₃,h₄,hc',
      sq_nonneg (3*0.19805009405654216*t - 2*0.4751130463442497911)]

end FlatteningBorderRank.RealExample
