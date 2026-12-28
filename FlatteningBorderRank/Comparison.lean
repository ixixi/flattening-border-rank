module

public import FlatteningBorderRank.Alternating
public import FlatteningBorderRank.Refinement

/-! # Comparison with earlier bounds and the three-factor obstructions -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

/-- The numerical complex border bound in Theorem 1 of Cala, Release 008. -/
def calaBound (r : ℕ) : ℕ := r ^ (3 * (r - 1)) * r * 4 ^ (r - 1)

/-- Savings in the explicit cap, using only the central binomial estimate. -/
theorem K_comparison {r : ℕ} (hr : 2 ≤ r) :
    r ^ (r + 1 - (r - 1) / 2) * K r ≤ calaBound r := by
  unfold K calaBound
  rw [← Nat.mul_assoc, ← pow_add, ← pow_succ,
    show r + 1 - (r - 1) / 2 + (2 * (r - 1) + (r - 1) / 2 - 1) =
      3 * (r - 1) + 1 by omega]
  apply Nat.mul_le_mul_left
  simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using
    Nat.choose_le_two_pow (2 * (r-1)) (r-1)

theorem comparison_values :
    (calaBound 2, calaBound 3, calaBound 4, calaBound 5) =
      (64, 34992, 67108864, 312500000000) ∧
    (K 2, K 3, K 4, K 5) = (4, 486, 81920, 136718750) ∧
    (binaryK 2, binaryK 3, binaryK 4, binaryK 5) = (4, 48, 640, 8960) :=
  ⟨by decide, bound_values.1, bound_values.2.1⟩

/-- The precise improvement over the earlier general bound. -/
theorem sharpK_improvement (r : ℕ) : r ^ ((r-1)/2) * sharpK r = K r := by
  unfold sharpK localK K
  rw [← Nat.mul_assoc, ← pow_add,
    show (r-1)/2 + (2 * (r-1) - 1) = 2 * (r-1) + (r-1)/2 - 1 by omega]

theorem sharpK_comparison {r : ℕ} (hr : 2 ≤ r) :
    r ^ (r+1) * sharpK r ≤ calaBound r := by
  have h := K_comparison hr
  rw [← sharpK_improvement, ← Nat.mul_assoc, ← pow_add,
    Nat.sub_add_cancel (by omega)] at h
  exact h

/-- For r ≥ 3 the remaining general bound already dominates r^r. -/
theorem sharpK_growth {r : ℕ} (hr : 3 ≤ r) : r ^ r ≤ sharpK r := by
  unfold sharpK localK
  exact (Nat.pow_le_pow_right (by omega : 0 < r)
    (by omega : r ≤ 2 * (r-1) - 1)).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega)))

theorem sharpK_values :
    (sharpK 2, sharpK 3, sharpK 4, sharpK 5) = (4, 162, 20480, 5468750) ∧
    (localK 2 2, localK 2 3, localK 2 4, localK 2 5) = (4, 48, 640, 8960) ∧
    (K 2, K 3, K 4, K 5) = (4, 486, 81920, 136718750) :=
  ⟨by decide, bound_values.2.1, bound_values.1⟩

theorem improvement_values :
    K 2 = 1 * sharpK 2 ∧ K 3 = 3 * sharpK 3 ∧ K 4 = 4 * sharpK 4 ∧
    K 5 = 25 * sharpK 5 ∧ K 10 = 10000 * sharpK 10 := by decide

namespace Cube

/-- A real input witnessing a lower bound for the cap after complexification. -/
def witness (r n : ℕ) : Prop :=
  ∃ X : Arr ℝ (format r), AllCuts r X ∧
    ¬ BorderRankLE (m := format r) (n-1) (fun a => (X a : ℂ))

theorem comparison_lower : witness 2 2 ∧ witness 3 5 ∧ witness 4 7 ∧ witness 5 10 :=
  ⟨lower (by decide) (by decide), ⟨alternating, alternating_lower⟩,
   four, lower (by decide) (by decide)⟩

end Cube
end FlatteningBorderRank
end
end
