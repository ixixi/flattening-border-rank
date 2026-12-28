module

public import FlatteningBorderRank.Algebra.RealRelative

/-! # The half-error threshold -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox

variable {d k : ℕ}

theorem binTail_reflect (hd : 0 < d) (hk : k ≤ d) :
    binTail d k + binTail d (d-k) = 2 ^ (d-1) := by
  induction k with
  | zero => simp [binTail_zero hd, binTail_vanish (le_refl d)]
  | succ k ih =>
    have h := ih (by omega)
    rw [binTail_diff (by omega : k < d)] at h
    rw [binTail_diff (by omega : d-(k+1) < d), show d-(k+1)+1 = d-k by omega,
      show d-(k+1) = d-1-k by omega, Nat.choose_symm (by omega : k ≤ d-1)]
    exact (add_assoc _ _ _).symm.trans (by simpa [add_assoc, add_comm, add_left_comm] using h)

theorem binTail_decreasing {j : ℕ} (h : k < j) (hj : j ≤ d) : binTail d j < binTail d k := by
  have hsub : Finset.Ico j d ⊆ Finset.Ico (k+1) d :=
    Finset.Ico_subset_Ico h le_rfl
  exact lt_of_le_of_lt (by
    unfold binTail
    exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset hsub)) (binTail_strict (h.trans_le hj))

theorem half_iff (hd : 0 < d) : 1 / 2 ≤ relTail d k ↔ 2 * k ≤ d := by
  by_cases hk : d < k
  · simp [relTail, binTail_vanish hk.le, show ¬ 2*k ≤ d by omega]
  rw [relTail, le_div_iff₀ (by positivity), ← binTail_reflect hd (le_of_not_gt hk)]
  rcases lt_trichotomy k (d-k) with h | h | h
  · have := binTail_decreasing h (by omega : d-k ≤ d)
    exact iff_of_true (by linarith) (by omega)
  · have := congrArg (binTail d) h
    exact iff_of_true (by linarith) (by omega)
  · have := binTail_decreasing h (by omega : k ≤ d)
    exact iff_of_false (by linarith) (by omega)

theorem half_lower (hd : 0 < d) (hk : 2 * k ≤ d) {c : ℂ} (hc : c ≠ 0)
    {Y : Arr ℝ (format d)} (hy : BorderRankLE k Y) :
    1 / 2 ≤ relSqErr c Y :=
  ((half_iff hd).mpr hk).trans (relative_lower hd hc hy)

end FlatteningBorderRank.RealExample
end
end
