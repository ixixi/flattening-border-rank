module

public import FlatteningBorderRank.Algebra.GapBudget

@[expose] public section
namespace FlatteningBorderRank.RealExample

/-- Values of the limiting ratio in the coefficient-budget comparison. -/
theorem gap_halving_values :
    let f (k : ℕ) := (2 : ℝ) ^ ((↑(k-1) : ℝ)/2)
    (f 2, f 3, f 4, f 5, f 11, f 21) = (Real.sqrt 2, 2, (2:ℝ)^((3 : ℝ)/2), 4, 32, 1024) := by
  have h (n : ℕ) : (2 : ℝ) ^ (↑(2*n) / 2 : ℝ) = 2 ^ n := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num), Real.rpow_natCast]
  change ((2:ℝ)^((↑(1:ℕ):ℝ)/2), (2:ℝ)^((↑(2*1:ℕ):ℝ)/2), (2:ℝ)^((↑(3:ℕ):ℝ)/2),
    (2:ℝ)^((↑(2*2:ℕ):ℝ)/2), (2:ℝ)^((↑(2*5:ℕ):ℝ)/2), (2:ℝ)^((↑(2*10:ℕ):ℝ)/2)) = _
  rw [h 1, h 2, h 5, h 10, Real.sqrt_eq_rpow]
  norm_num
end FlatteningBorderRank.RealExample
end
