module

public import FlatteningBorderRank.Algebra.CapAction

/-! # The zero coefficient cap

The feasible tensor is unique, although every choice of unit factors is allowed.
The normalized value needs a nonzero amplitude and positive order.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox

variable {d k : ℕ} {c : ℂ}

theorem zeroCap_weights (c : ℂ) (w : Fin k → ℝ) :
    (∀ j, |w j| ≤ 0 * ‖c‖) ↔ w = 0 := by
  constructor
  · intro h
    funext j
    exact abs_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using h j) (abs_nonneg _))
  · rintro rfl
    simp

theorem zeroCap_tensor (v : Fin k → Fin d → Circle) : weightedSum 0 v = 0 := by
  funext a
  simp [weightedSum]

theorem zeroCap_gap (d k : ℕ) (c : ℂ) :
    gap d k c 0 = gapError c k (d := d) 0 ∧
    symGap d k c 0 = gapError c k (d := d) 0 := by
  constructor
  · obtain ⟨w,v,hw,he⟩ := (gap_min d k c le_rfl).1
    rw [(zeroCap_weights c w).mp hw, zeroCap_tensor] at he
    exact he.symm
  · obtain ⟨w,z,hw,he⟩ := (symGap_min d k c le_rfl).1
    rw [(zeroCap_weights c w).mp hw, zeroCap_tensor] at he
    exact he.symm

theorem zeroCap_minimum (c : ℂ) (k : ℕ) (Y : Arr ℝ (format d)) :
    CapMinimum c k 0 Y ↔ Y = 0 := by
  constructor
  · rintro ⟨⟨w,v,hw,rfl⟩,_⟩
    rw [(zeroCap_weights c w).mp hw, zeroCap_tensor]
  · rintro rfl
    exact ⟨⟨0,1,(zeroCap_weights c 0).mpr rfl,(zeroCap_tensor 1).symm⟩,
      (zeroCap_gap d k c).1.symm⟩

theorem zeroCap_values (hd : 0 < d) (k : ℕ) (hc : c ≠ 0) :
    gap d k c 0 = 2 ^ (d-1) - binTail d k ∧
    symGap d k c 0 = 2 ^ (d-1) - binTail d k := by
  rw [(zeroCap_gap d k c).1, (zeroCap_gap d k c).2, gapError, sub_zero, sqF_T hd,
    mul_div_cancel_right₀ _ (Complex.normSq_pos.mpr hc).ne']
  exact ⟨rfl,rfl⟩

end FlatteningBorderRank.RealExample
end
end
