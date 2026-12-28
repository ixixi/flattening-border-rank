module

public import FlatteningBorderRank.Algebra.RealRelative

/-! # Fixed relative accuracy

The second moment of twice the centered Hamming weight gives an
explicit bound for the least ordinary budget, including equality cases.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Asymptotics

variable {d n k : ℕ} {c : ℂ} {ε : ℝ}

theorem mass_sum (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)) = 2 ^ n := by
  exact_mod_cast Nat.sum_range_choose n

theorem variance_sum (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (2 * j - (n : ℝ)) ^ 2) =
      (n : ℝ) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pascal_sum n (fun j => (2 * j - ((n+1 : ℕ) : ℝ)) ^ 2)]
    have h (j : ℕ) : (n.choose j : ℝ) * ((2 * j - ((n+1 : ℕ) : ℝ)) ^ 2 +
        (2 * ((j+1 : ℕ) : ℝ) - ((n+1 : ℕ) : ℝ)) ^ 2) =
        2 * ((n.choose j : ℝ) * (2 * j - (n : ℝ)) ^ 2) + 2 * (n.choose j : ℝ) := by
      push_cast
      ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ih, mass_sum]
    push_cast
    ring

theorem tail_mass_sum (n k : ℕ) :
    (∑ j ∈ Finset.range (n+1), if k ≤ j then (n.choose j : ℝ) else 0) =
      binTail (n+1) k := by
  have hf : (Finset.range (n+1)).filter (fun j => k ≤ j) = Finset.Ico k (n+1) := by
    ext i
    simp [and_comm]
  rw [← Finset.sum_filter, hf, binTail, Nat.add_sub_cancel, Nat.cast_sum]

theorem chebyshev_upper (h : (n : ℝ) ≤ 2 * k) :
    relTail (n+1) k * (2 * k - (n : ℝ)) ^ 2 ≤ n := by
  rw [relTail, Nat.add_sub_cancel, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    ← variance_sum, ← tail_mass_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  split
  · rename_i hj
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast hj
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [zero_mul]
  positivity

theorem chebyshev_lower (h : 2 * k ≤ (n : ℝ)) :
    (1 - relTail (n+1) k) * ((n : ℝ) - 2 * k) ^ 2 ≤ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [relTail, Nat.add_sub_cancel, ← div_self hp.ne', ← sub_div, div_mul_eq_mul_div,
    div_le_iff₀ hp, ← variance_sum, ← mass_sum, ← tail_mass_sum,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  split
  · rw [sub_self, zero_mul]
    positivity
  rename_i hj
  rw [sub_zero]
  have hjk : (j : ℝ) < k := by exact_mod_cast (lt_of_not_ge hj)
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem leastTerms_bounds (hc : c ≠ 0) (hε : 0 < ε) (hε' : ε < 1) (n : ℕ) :
    |(leastTerms (n+1) c ε : ℝ) - ((n+1 : ℕ) : ℝ) / 2| ≤
      (1 + Real.sqrt n / Real.sqrt (min (ε^2) (1-ε^2))) / 2 := by
  let k := leastTerms (n+1) c ε
  let m := min (ε^2) (1-ε^2)
  have hm : 0 < m := lt_min (pow_pos hε _) (by nlinarith)
  have h0 : 0 ≤ Real.sqrt n / Real.sqrt m := by positivity
  have hdev (x : ℝ) (hx : m * x^2 ≤ n) : x ≤ Real.sqrt n / Real.sqrt m := by
    rw [← Real.sqrt_div (by positivity)]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hm).mpr (by rwa [mul_comm]))
  have hL : (n : ℝ) - 2 * k ≤ Real.sqrt n / Real.sqrt m := by
    by_cases hx : 2 * (k : ℝ) ≤ n
    · obtain ⟨Y, hY, he⟩ := (leastTerms_spec (Nat.succ_pos n) c ε).1
      have ht : relTail (n+1) k ≤ ε ^ 2 := (relative_lower (Nat.succ_pos n) hc hY.border).trans he
      have hl : m ≤ 1 - relTail (n+1) k := (min_le_right _ _).trans (by linarith)
      exact hdev _ ((mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (chebyshev_lower hx))
    linarith
  have hU : 2 * ((k : ℝ) - 1) - n ≤ Real.sqrt n / Real.sqrt m := by
    by_cases hx : (n : ℝ) ≤ 2 * ((k : ℝ) - 1)
    · have hk : 1 ≤ k := by
        by_contra! h
        have ht : (k : ℝ) < 1 := by exact_mod_cast h
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hk] at hx ⊢
      have ht : ε ^ 2 ≤ relTail (n+1) (k-1) := by
        by_contra! h
        have he : Feasible (n+1) c ε (k-1) :=
          (feasible_iff (Nat.succ_pos n) hc).mpr (.inl h)
        have : k ≤ k-1 := (leastTerms_le_iff (Nat.succ_pos n)).mpr he
        omega
      exact hdev _ ((mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ht)
        (sq_nonneg _)).trans (chebyshev_upper hx))
    linarith
  change |(k : ℝ) - ((n+1 : ℕ) : ℝ) / 2| ≤ (1 + Real.sqrt n / Real.sqrt m) / 2
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem leastTerms_asymptotic (hc : c ≠ 0) (hε : 0 < ε) (hε' : ε < 1) :
    (fun d : ℕ => (leastTerms d c ε : ℝ) - (d : ℝ) / 2) =O[atTop]
      (fun d : ℕ => Real.sqrt (d : ℝ)) := by
  let m := min (ε^2) (1-ε^2)
  apply IsBigO.of_bound ((1 + 1 / Real.sqrt m) / 2)
  filter_upwards [eventually_ge_atTop 1] with d hd
  cases d with
  | zero => omega
  | succ n =>
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (leastTerms_bounds hc hε hε' n).trans
    have h1 : (1 : ℝ) ≤ Real.sqrt ((n+1 : ℕ) : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      simp
    have h2 : Real.sqrt n ≤ Real.sqrt ((n+1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by simp)
    have h3 := div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg m)
    change (1 + Real.sqrt n / Real.sqrt m) / 2 ≤ _
    simp only [div_eq_mul_inv] at h3 ⊢
    linarith

end FlatteningBorderRank.RealExample
end
end
