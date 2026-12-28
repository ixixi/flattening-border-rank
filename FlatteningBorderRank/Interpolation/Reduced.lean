module

public import FlatteningBorderRank.Interpolation.Ordinary

/-! # Fitting a conjugate pair into the direction count -/

@[expose] public section
namespace FlatteningBorderRank

variable {a s : ℕ}

/-- At most three doublings may be missing at a commuting node near the root.
For a component of size at least seven the remaining doublings suffice. -/
theorem large_pair_directions (hs : 7 ≤ s) (ha : s+s ≤ a+3) :
    (2*s-1) * count a s ≤ count a (s+s) := by
  have hpow : 2*s-1 ≤ 2^(s-3) := by
    clear ha
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s hs ih =>
      rw [show s+1-3 = s-3+1 by omega, pow_succ]
      omega
  exact (Nat.mul_le_mul_right _ hpow).trans
    ((count_growth (r := a) (a := s) (b := s-3) (by omega) (by omega)).trans
      (count_mono_right _ (by omega)))

/-- A whole pair fits in the directions for its combined size. The exceptional
case a = 2 at the root with rank three needs only s = 1. -/
theorem pair_directions (hs : 0 < s) (ha : 2 ≤ a) (ht : s+s ≤ a+2)
    (hex : a = 2 → s = 1) :
    (2*s-1) * count a s ≤ budget a (s+s) := by
  by_cases h : s+s ≤ a
  · exact pair_cost hs h
  rw [budget_pos (by omega : 0 < s+s)]
  by_cases hlarge : 7 ≤ s
  · exact large_pair_directions hlarge (by omega)
  have hu : s ≤ 6 := by omega
  have hlo : s+s-2 ≤ a := by omega
  have hhi : a ≤ s+s-1 := by omega
  interval_cases s <;> interval_cases a <;> first | omega | decide

/-- The next level allows three halves of the direction count. -/
theorem pair_directions_scaled (hs : 0 < s) (ha : 2 ≤ a) (ht : s+s ≤ a+3) :
    (2*s-1) * count a s ≤ 3 * budget a (s+s) / 2 := by
  by_cases h : s+s ≤ a
  · have := pair_cost hs h
    omega
  rw [budget_pos (by omega : 0 < s+s)]
  by_cases hlarge : 7 ≤ s
  · have := large_pair_directions hlarge ht
    omega
  have hu : s ≤ 6 := by omega
  have hlo : s+s-3 ≤ a := by omega
  have hhi : a ≤ s+s-1 := by omega
  interval_cases s <;> interval_cases a <;> first | omega | decide

theorem scaled_budget_superadd (ha : 2 ≤ a) (i j : ℕ) :
    3 * budget a i / 2 + 3 * budget a j / 2 ≤ 3 * budget a (i+j) / 2 := by
  have := budget_superadd ha i j
  omega

end FlatteningBorderRank
end
