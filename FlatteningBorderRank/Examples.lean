module

public import FlatteningBorderRank.WExample
public import FlatteningBorderRank.Algebra.RealInterpolation
public import FlatteningBorderRank.Algebra.RealNonattainment

/-! # Exact ranks and the sharp approximation threshold in the binary examples -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d k : ℕ}

theorem WExample.border_iff (hd : 2 ≤ d) :
    BorderRankLE k (WExample.W d) ↔ 2 ≤ k := by
  refine ⟨fun h => ?_, fun hk => (WExample.border (by omega : 0 < d)).mono hk⟩
  by_contra! hk
  exact WExample.not_border_one hd (h.mono (by omega))

namespace RealExample

theorem border_iff (hd : 0 < d) {c : ℂ} (hc : c ≠ 0) :
    BorderRankLE k (T d c) ↔ d ≤ k := by
  refine ⟨fun h => ?_, fun hk => ((real_rank hd c).mono hk).border⟩
  by_contra! hk
  exact not_border hd hc (h.mono (by omega))

theorem rank_iff (hd : 0 < d) {c : ℂ} (hc : c ≠ 0) :
    RankLE k (T d c) ↔ d ≤ k :=
  ⟨fun h => (border_iff hd hc).mp h.border, fun hk => (real_rank hd c).mono hk⟩

/-- For ordinary rank the threshold is an infimum. -/
theorem error_glb (hd : 0 < d) (c : ℂ) :
    IsGLB {e : ℝ | ∃ Y : Arr ℝ (format d), RankLE (d - 1) Y ∧
      sqF (T d c - Y) = e} (Complex.normSq c) := by
  constructor
  · rintro _ ⟨Y, hY, rfl⟩
    exact separation hd c hY
  · intro b hb
    by_contra! h
    obtain ⟨Y, hY, he⟩ := separation_sharp hd c b h
    exact he.not_ge (hb (show sqF (T d c - Y) ∈ _ from ⟨Y, hY, rfl⟩))

/-- For border rank the same threshold is attained. -/
theorem error_minimum (hd : 0 < d) (c : ℂ) :
    IsLeast {e : ℝ | ∃ Y : Arr ℝ (format d), BorderRankLE (d - 1) Y ∧
      sqF (T d c - Y) = e} (Complex.normSq c) := by
  refine ⟨best_border_approximation hd c, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  exact border_separation hd c hY

/-- The ordinary infimum is attained exactly in the two small formats or at zero. -/
theorem error_attained_iff (hd : 0 < d) (c : ℂ) :
    (∃ Y : Arr ℝ (format d), RankLE (d - 1) Y ∧ sqF (T d c - Y) = Complex.normSq c) ↔
      d ≤ 2 ∨ c = 0 := by
  constructor
  · rintro ⟨Y, hY, he⟩
    by_contra! h
    exact (strict_separation (by omega : 3 ≤ d) h.2 hY).ne he.symm
  rintro (h | rfl)
  · interval_cases d
    · refine ⟨0, ⟨0, Nat.zero_le _, fun i => Fin.elim0 i, by simp⟩, ?_⟩
      have he : T 1 c = defect 0 c := by
        funext a
        simp [T, defect, Subsingleton.elim (tail a) 0]
      rw [sub_zero, he, defect_error]
    · obtain ⟨Y, hY, he⟩ := best_border_approximation (d := 2) hd c
      exact ⟨Y, rank_one_of_allCuts hd hY.allCuts, he⟩
  · refine ⟨0, ⟨0, Nat.zero_le _, fun i => Fin.elim0 i, by simp⟩, ?_⟩
    simp [sqF, T]

end RealExample
end FlatteningBorderRank
end
end
