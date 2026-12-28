module

public import FlatteningBorderRank.Interpolation.Grid
public import FlatteningBorderRank.Support

/-! # Total interpolation budget, including paired real components -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {r s a b : ℕ}

/-- A component of size s+1 takes at least twice the budget of one of size s. -/
theorem count_double (hs : 0 < s) (hlt : s < r) :
    2 * count r s ≤ count r (s + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  simp only [count, Nat.succ_sub_one, ← Nat.add_assoc, ← Nat.add_one_mul_choose_eq]
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem count_growth (ha : 0 < a) (hab : a + b ≤ r) :
    2 ^ b * count r a ≤ count r (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (count_double (by omega) (by omega))

theorem count_superadd (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ r) :
    count r a + count r b ≤ count r (a + b) := by
  have ha' : 2 * count r a ≤ count r (a+b) :=
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : b ≠ 0) 2)).trans (count_growth ha hab)
  have hb' : 2 * count r b ≤ count r (a+b) := by
    rw [Nat.add_comm a b]
    exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : a ≠ 0) 2)).trans
      (count_growth hb (by omega))
  omega

/-- An empty collection of components costs zero. -/
def budget (r s : ℕ) := if s = 0 then 0 else count r s

@[simp] theorem budget_zero (r : ℕ) : budget r 0 = 0 := by simp [budget]

theorem budget_pos (hs : 0 < s) : budget r s = count r s := ite_eq_right hs.ne'

theorem budget_add (hab : a + b ≤ r) : budget r a + budget r b ≤ budget r (a+b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [budget_pos ha, budget_pos hb, budget_pos (Nat.add_pos_left ha b)]
  exact count_superadd ha hb hab

theorem budget_sum {ι : Type} (s : ι → ℕ) (S : Finset ι)
    (ht : ∑ i ∈ S, s i ≤ r) : ∑ i ∈ S, budget r (s i) ≤ budget r (∑ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S h ih =>
    rw [Finset.sum_insert h] at ht
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (Nat.add_le_add_left (ih (by omega)) _).trans (budget_add ht)

theorem pair_cost (hs : 0 < s) (hr : s + s ≤ r) :
    (2 * s - 1) * count r s ≤ budget r (s + s) := by
  have h : 2 * s - 1 ≤ 2 ^ s := by
    clear hs hr
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ]
      by_cases hs : s = 0
      · simp [hs]
      have := Nat.le_self_pow hs 2
      omega
  rw [budget_pos (by omega : 0 < s + s)]
  exact (Nat.mul_le_mul_right _ h).trans (count_growth hs hr)

/-- General bound after accounting for the component sizes and one free coefficient axis. -/
def K (r : ℕ) : ℕ :=
  r ^ (2 * (r - 1) + (r - 1) / 2 - 1) * Nat.choose (2 * (r - 1)) (r - 1)

/-- Bound for local dimensions at most two. -/
def binaryK (r : ℕ) : ℕ :=
  2 ^ (2 * (r - 1) - 1) * Nat.choose (2 * (r - 1)) (r - 1)

@[simp] theorem K_one : K 1 = 1 := by decide
@[simp] theorem binaryK_one : binaryK 1 = 1 := by decide

theorem K_mono : Monotone K := by
  intro a b hab
  unfold K
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain rfl : a = b := by omega
    exact le_rfl
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hab _).trans
    (Nat.pow_le_pow_right hb (by omega))) ?_
  refine (Nat.choose_le_choose _ (show 2 * (a - 1) ≤ 2 * (b - 1) by omega)).trans ?_
  simpa using Nat.choose_le_middle (a - 1) (2 * (b - 1))

theorem binaryK_mono : Monotone binaryK := by
  intro a b hab
  unfold binaryK
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) ?_
  refine (Nat.choose_le_choose _ (show 2 * (a - 1) ≤ 2 * (b - 1) by omega)).trans ?_
  simpa using Nat.choose_le_middle (a - 1) (2 * (b - 1))

theorem mul_K (hr : 1 ≤ r) : r * K r = J r := by
  rcases hr.eq_or_lt with rfl | h
  · simp
  unfold K J
  rw [← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]

theorem K_le_J (hr : 1 ≤ r) : K r ≤ J r :=
  (Nat.le_mul_of_pos_left _ hr).trans_eq (mul_K hr)

theorem binaryK_le_K (hr : 1 ≤ r) : binaryK r ≤ K r := by
  rcases hr.eq_or_lt with rfl | h
  · simp
  unfold K binaryK
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right hr (by omega)))

end FlatteningBorderRank
end
end
