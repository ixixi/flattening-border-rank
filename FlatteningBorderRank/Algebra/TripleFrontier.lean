module

public import FlatteningBorderRank.Algebra.TripleRange
public import FlatteningBorderRank.Algebra.TripleCritical

/-! # Uniform lower bound for the first return of symmetric optimality -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

theorem gap_three_uniform {a : ℝ} (ha : 0 < a) (hb : a < tripleCritical) :
    ∀ᶠ d : ℕ in atTop, a < tripleThreshold d / d ∧
      ∀ A : ℝ, 0 < A → A ≤ a*d → ∀ c : ℂ, c ≠ 0 →
        gap d 3 c A < symGap d 3 c A ∧
        ∀ Y : Arr ℝ (format d), CapMinimum c 3 A Y → ¬ Symmetric Y := by
  have h := (tripleH_lt_iff ha).mpr hb
  filter_upwards [eventually_gt_atTop 0, tripleThreshold_bound ha h,tripleRange ha h]
    with d hd h₁ h₂
  refine ⟨h₁,fun A hA hA' c hc => ⟨?_,(h₂ A hA hA').2 c hc⟩⟩
  rw [← sub_pos, tripleGap_diff hd hc hA]
  exact mul_pos (by positivity) (sub_pos.mpr (h₂ A hA hA').1)

theorem tripleSym_asymptotic {A : ℕ → ℝ} {a : ℝ} (hA : ∀ᶠ d in atTop, 0 < A d)
    (ha : 0 < a) (ht : Tendsto (fun d : ℕ => A d / d) atTop (𝓝 a)) :
    Tendsto (fun d : ℕ => (d:ℝ) * (tripleSymMin d (A d) - tripleMin d (A d)))
      atTop (𝓝 (2/a - tripleH a)) ∧
      (0 < 2/a - tripleH a ↔ a < tripleCritical) ∧
      (2/a - tripleH a = 0 ↔ tripleCritical ≤ a) := by
  refine ⟨?_,by rw [sub_pos,tripleH_lt_iff ha],by rw [sub_eq_zero,eq_comm,tripleH_eq_iff ha]⟩
  simpa only [mul_sub] using (tripleSymLinear hA ha ht).sub (tripleLinear hA ha ht)

end FlatteningBorderRank.RealExample
