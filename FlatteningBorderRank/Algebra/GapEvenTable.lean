module

public import FlatteningBorderRank.Algebra.GapEven

/-! # Rational enclosures for the endpoint ratios

All signs below are certified by rational arithmetic in the triangular
recursion. The interval widths also certify the rounded cubic corrections.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

theorem jacA_bracket {m : ℕ} (hm : 1 ≤ m) {l r : ℝ}
    (hl : l ∈ Set.Icc 0 (1/2)) (hr : r ∈ Set.Icc 0 (1/2))
    (hl' : eval (-1) (jacI m l) < 0) (hr' : 0 < eval (-1) (jacI m r)) :
    l < jacA m ∧ jacA m < r := by
  have h := Set.Ioo_subset_Icc_self (jacA_mem hm)
  rw [← jacI_neg_one hm] at hl' hr'
  exact ⟨(jacI_strict hm).lt_iff_lt hl h |>.mp hl', (jacI_strict hm).lt_iff_lt h hr |>.mp hr'⟩

theorem jacA_bracket_four :
    0.4472135954999 < jacA 1 ∧ jacA 1 < 0.4472135955000 := by
  apply jacA_bracket (by decide) <;> norm_num [Set.mem_Icc, jacI_four]

theorem jacA_bracket_six :
    0.4923155771378 < jacA 2 ∧ jacA 2 < 0.4923155771379 := by
  apply jacA_bracket (by decide) <;> norm_num [Set.mem_Icc, jacI_six]

theorem jacA_bracket_eight :
    0.4974309194940 < jacA 3 ∧ jacA 3 < 0.4974309194941 := by
  apply jacA_bracket (by decide)
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  all_goals norm_num [jacI_scalar, sum_range_succ, jacFreq, jacRatio, jacParam, jacC_top,
    jacC.eq_1 3 _ 0, jacC.eq_1 3 _ 1, jacC.eq_1 3 _ 2]

theorem jacA_bracket_ten :
    0.4988312258053 < jacA 4 ∧ jacA 4 < 0.4988312258054 := by
  apply jacA_bracket (by decide)
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  all_goals norm_num [jacI_scalar, sum_range_succ, jacFreq, jacRatio, jacParam, jacC_top,
    jacC.eq_1 4 _ 0, jacC.eq_1 4 _ 1, jacC.eq_1 4 _ 2, jacC.eq_1 4 _ 3]

set_option maxHeartbeats 2000000 in
theorem jacA_bracket_twenty :
    0.4998805092921 < jacA 9 ∧ jacA 9 < 0.4998805092922 := by
  apply jacA_bracket (by decide)
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  all_goals norm_num [jacI_scalar, sum_range_succ, jacFreq, jacRatio, jacParam, jacC_top,
    jacC.eq_1 9 _ 0, jacC.eq_1 9 _ 1, jacC.eq_1 9 _ 2, jacC.eq_1 9 _ 3, jacC.eq_1 9 _ 4,
    jacC.eq_1 9 _ 5, jacC.eq_1 9 _ 6, jacC.eq_1 9 _ 7, jacC.eq_1 9 _ 8]

/-- Rounding to ten places for the endpoint fraction and six for its
cubic correction. -/
def jacRounded (m : ℕ) (a b : ℝ) : Prop :=
  |jacA m - a| < 1/20000000000 ∧ |jacFreq m ^ 3 * (1/2 - jacA m) - b| < 1/2000000

theorem jacA_values :
    jacRounded 1 0.4472135955 1.425233 ∧ jacRounded 2 0.4923155771 0.960553 ∧
    jacRounded 3 0.4974309195 0.881195 ∧ jacRounded 4 0.4988312258 0.852036 ∧
    jacRounded 9 0.4998805093 0.819587 := by
  have h₁ := jacA_bracket_four
  have h₂ := jacA_bracket_six
  have h₃ := jacA_bracket_eight
  have h₄ := jacA_bracket_ten
  have h₉ := jacA_bracket_twenty
  norm_num [jacRounded, jacFreq, abs_lt] at *
  constructor
  · constructor <;> constructor <;> linarith only [h₁.1, h₁.2]
  constructor
  · constructor <;> constructor <;> linarith only [h₂.1, h₂.2]
  constructor
  · constructor <;> constructor <;> linarith only [h₃.1, h₃.2]
  constructor
  · constructor <;> constructor <;> linarith only [h₄.1, h₄.2]
  constructor <;> constructor <;> linarith only [h₉.1, h₉.2]

end FlatteningBorderRank.RealExample
