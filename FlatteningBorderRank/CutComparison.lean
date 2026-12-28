module

public import FlatteningBorderRank.LocalLower
public import FlatteningBorderRank.Refinement

/-! # Full and weight-three counts for binary tensors -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.LocalLower
open SimApprox

variable {d m k r : ℕ}

def fullCount (m : ℕ) := ((2^m)^2 + m) / (m+1)

def cubicCount (r : ℕ) := (r^2 + 17 - 5*r) / 6

theorem full_iff : k < fullCount m ↔ k * (m+1) < (2^m)^2 := by
  rw [fullCount, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul]
  omega

theorem cubic_iff : k < cubicCount r ↔ 6*k + 5*r < r^2 + 12 := by
  unfold cubicCount
  omega

theorem full_witness (m : ℕ) :
    ∃ Y : Arr ℕ (format (2*m+1) 2),
      AllCuts (2^m) (m := format (2*m+1) 2) (fun a => (Y a : ℂ)) ∧
      ¬ BorderRankLE (m := format (2*m+1) 2) (fullCount m-1) (fun a => (Y a : ℂ)) := by
  apply odd_lower (by decide)
  have hp : 0 < fullCount m := full_iff.mpr (by simp)
  have h := (full_iff (m := m) (k := fullCount m-1)).mp (by omega)
  nlinarith

/-- Among all orders allowed by the ambient cut bound 2^(d/2) ≤ r < 2^(m+1),
choosing order 2m+1 gives the largest full-coordinate count. -/
theorem full_max (hd : 2^(d/2) ≤ r) (hr : r < 2^(m+1)) (hk : k*(d+1) < 2^d) :
    k < fullCount m := by
  have he : d/2 < m+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hd.trans_lt hr)
  have aux (j : ℕ) (hj : d ≤ j) : k*(j+1) < 2^j := by
    induction j, hj using Nat.le_induction with
    | base => exact hk
    | succ j _ ih =>
      rw [pow_succ]
      nlinarith
  have h := aux (2*m+1) (by omega)
  rw [pow_succ, mul_comm 2 m, pow_mul] at h
  rw [full_iff]
  nlinarith

theorem full_mono : Monotone fullCount := by
  intro m n h
  have hp : 0 < fullCount m := full_iff.mpr (by simp)
  have hh := (full_iff (m := m) (k := fullCount m-1)).mp (by omega)
  have he : 2^((2*m+1)/2) ≤ 2^m := by rw [show (2*m+1)/2 = m by omega]
  have hx : (fullCount m-1)*(2*m+1+1) < 2^(2*m+1) := by
    rw [pow_succ, mul_comm 2 m, pow_mul]
    nlinarith
  have := full_max he (Nat.pow_lt_pow_right (by decide) (by omega : m < n+1)) hx
  omega

theorem cubic_mono (hr : 3 ≤ r) (h : r ≤ d) : cubicCount r ≤ cubicCount d := by
  have he : r^2 + 5*d ≤ d^2 + 5*r := by nlinarith
  unfold cubicCount
  omega

/-- Include ceiling effects in the logarithmic comparison. -/
theorem dyadic_ratio (h : 6 ≤ m) :
    6 * cubicCount (2^m) < (m+1) * fullCount m ∧
      (m+1) * fullCount m < 7 * cubicCount (2^m) := by
  let r := 2^m
  have hr : 64 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hm : m < r := Nat.lt_two_pow_self
  have hf : r^2 ≤ (m+1)*fullCount m := by
    rw [mul_comm]
    exact le_of_not_gt (fun hh => (lt_irrefl _ ((full_iff (m := m)).mpr hh)))
  have hu : (m+1)*fullCount m ≤ r^2 + m := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hb : r^2 + 12 ≤ 6*cubicCount r + 5*r :=
    le_of_not_gt (fun hh => lt_irrefl _ ((cubic_iff (r := r)).mpr hh))
  have hc : 6*cubicCount r ≤ r^2 + 17 - 5*r := Nat.mul_div_le _ _
  change 6 * cubicCount r < _ ∧ _ < 7 * cubicCount r
  have : 5*r ≤ r^2 := by nlinarith
  constructor
  · omega
  · nlinarith

theorem dyadic_crossover (h : 2 ≤ m) :
    (m ≤ 5 → cubicCount (2^m) < fullCount m) ∧
    (6 ≤ m → fullCount m < cubicCount (2^m)) := by
  constructor
  · intro hm
    interval_cases m <;> decide
  intro hm
  have he := (dyadic_ratio hm).2
  nlinarith

theorem qubit_values :
    (fullCount 1, fullCount 2, fullCount 3, fullCount 4, fullCount 5, fullCount 6) =
      (2,6,16,52,171,586) ∧
    (cubicCount 3, cubicCount 4, cubicCount 5, cubicCount 8, cubicCount 10,
      cubicCount 16, cubicCount 32, cubicCount 34, cubicCount 35, cubicCount 64) =
      (1,2,2,6,11,32,146,167,177,632) ∧
    (localK 2 8, localK 2 10) = (28114944,6372720640) := by
  simp only [Prod.mk.injEq]
  repeat' apply And.intro
  all_goals decide

/-- Include the jumps of the full count at powers of two. -/
theorem crossover (h : 3 ≤ r) (hl : 2^m ≤ r) (hu : r < 2^(m+1)) :
    (fullCount m < cubicCount r ↔
      13 ≤ r ∧ r ≤ 15 ∨ 21 ≤ r ∧ r ≤ 31 ∨ 35 ≤ r) ∧
    (fullCount m = cubicCount r ↔ r = 12 ∨ r = 20) := by
  by_cases h6 : 6 ≤ m
  · have h64 : 64 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) h6
    have := ((dyadic_crossover (by omega)).2 h6).trans_le (cubic_mono (by omega) hl)
    omega
  have hm : 1 ≤ m := by
    by_contra! hh
    interval_cases m
    omega
  have hh : m ≤ 5 := by omega
  have hn : ∀ l, 3 ≤ l → l ≤ r → cubicCount l ≤ cubicCount r :=
    fun _ a b => cubic_mono a b
  have hp : ∀ u, r ≤ u → cubicCount r ≤ cubicCount u := fun _ a => cubic_mono h a
  interval_cases m <;> norm_num at hl hu
  · have := hp 3 (by omega)
    norm_num [cubicCount,fullCount] at this ⊢
    omega
  · have := hp 7 (by omega)
    norm_num [cubicCount,fullCount] at this ⊢
    omega
  · interval_cases r <;> decide
  · interval_cases r <;> decide
  · by_cases h35 : 35 ≤ r
    · have he := hn 35 (by decide) h35
      have : fullCount 5 < cubicCount 35 := by decide
      omega
    have he := hp 34 (by omega)
    have : cubicCount 34 < fullCount 5 := by decide
    omega

/-- Rounding introduces no tie with the diagonal bound on the range of the construction. -/
theorem cubic_vs_diagonal (hr : 3 ≤ r) :
    (cubicCount r < r ↔ r ≤ 9) ∧ (r < cubicCount r ↔ 10 ≤ r) := by
  by_cases h : r ≤ 9
  · interval_cases r <;> decide
  have hq : r < cubicCount r := cubic_iff.mpr (by nlinarith)
  omega

/-- From m = 3 onward the full-array bound exceeds the diagonal bound. -/
theorem full_vs_diagonal (h : 3 ≤ r) (hl : 2^m ≤ r) (hu : r < 2^(m+1)) :
    (fullCount m < r ↔ r = 3 ∨ r = 7) ∧ (fullCount m = r ↔ r = 6) := by
  by_cases hm : 3 ≤ m
  · have he : 2*(m+1) ≤ 2^m := by
      clear hl hu
      induction m,hm using Nat.le_induction with
      | base => decide
      | succ m hm ih => rw [pow_succ]; omega
    have hf : r < fullCount m := full_iff.mpr (by
      calc
        _ < 2^(m+1)*(m+1) := Nat.mul_lt_mul_of_pos_right hu (by omega)
        _ = 2^m*(2*(m+1)) := by rw [pow_succ, mul_assoc]
        _ ≤ (2^m)^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ he)
    omega
  have : m ≤ 2 := by omega
  interval_cases m <;> norm_num [fullCount] at hl hu ⊢ <;> omega

/-- Comparing the weight-three support to both other witnesses, for a uniform
bound over all orders. The tying values remain exactly 12 and 20. -/
theorem cubic_vs_both (h : 3 ≤ r) (hl : 2^m ≤ r) (hu : r < 2^(m+1)) :
    (max (fullCount m) r < cubicCount r ↔
      13 ≤ r ∧ r ≤ 15 ∨ 21 ≤ r ∧ r ≤ 31 ∨ 35 ≤ r) ∧
    (max (fullCount m) r = cubicCount r ↔ r = 12 ∨ r = 20) := by
  obtain ⟨hf,he⟩ := crossover h hl hu
  obtain ⟨hd,hq⟩ := cubic_vs_diagonal h
  omega

theorem crossover_values :
    (cubicCount 12, cubicCount 13, cubicCount 16) = (16,20,32) ∧
    (fullCount 3, fullCount 4) = (16,52) := by decide

end FlatteningBorderRank.LocalLower
end
end
