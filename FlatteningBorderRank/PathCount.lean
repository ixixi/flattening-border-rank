module

public import FlatteningBorderRank.PathTriangle
public import Mathlib.Tactic.IntervalCases

/-! # Counting paths and the cost of real interpolation -/

@[expose] public section
namespace FlatteningBorderRank.Paths
open Finset

def paths (q : ℕ) : ℕ := (3^q - 1) / 2

theorem paths_eq (q : ℕ) : 2 * paths q + 1 = 3^q := by
  unfold paths
  induction q with
  | zero => decide
  | succ q ih => rw [pow_succ]; omega

theorem paths_succ (q : ℕ) : paths (q+1) = 3 * paths q + 1 := by
  have h := paths_eq (q+1)
  rw [pow_succ] at h
  have := paths_eq q
  omega

theorem paths_ge (q : ℕ) : q ≤ paths q := by
  induction q with
  | zero => exact Nat.zero_le _
  | succ q ih => rw [paths_succ]; omega

theorem paths_mono : Monotone paths :=
  monotone_nat_of_le_succ fun q => by rw [paths_succ]; omega

theorem paths_add (a b : ℕ) : paths (a+b) = paths a + paths b + 2 * paths a * paths b := by
  have h := paths_eq (a+b)
  rw [pow_add, ← paths_eq, ← paths_eq] at h
  nlinarith

def FitsSplit (f : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → f a + f b + b * f a + b * f a ≤ f (a+b)

theorem paths_split : FitsSplit paths := by
  intro a b _ _
  rw [paths_add]
  nlinarith [Nat.mul_le_mul_left (paths a) (paths_ge b)]

theorem FitsSplit.mul {f : ℕ → ℕ} (hf : FitsSplit f) (n : ℕ) :
    FitsSplit (fun q => n * f q) := by
  intro a b ha hb
  simpa only [mul_add, mul_left_comm n b] using Nat.mul_le_mul_left n (hf a b ha hb)

theorem total_paths (q : ℕ) : total (fun h => 2^h) q = paths q := by
  have h := add_pow (2 : ℕ) 1 q
  rw [sum_range_succ'] at h
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_id] at h
  have he : 2 * total (fun h => 2^h) q + 1 = (2+1)^q := by
    rw [h,total,mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
  have hp := paths_eq q
  change _ = 3^q at he
  omega

/-- The zero direction contributes only to the constant coefficient in exact interpolation. -/
def liftPrice (h : ℕ) : ℕ :=
  (if h = 0 then 2^h else 2^h - 1) * (2*h+1)

def weighted (q : ℕ) : ℕ :=
  if q ≤ 4 then total liftPrice q else (2*q-1) * paths q

theorem total_lift_le (q : ℕ) : total liftPrice q ≤ (2*q-1) * paths q := by
  rw [← total_paths, total, total, mul_sum]
  refine sum_le_sum fun h hh => ?_
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [mul_comm (2*q-1)]
  have := mem_range.mp hh
  exact Nat.mul_le_mul (by split; exact le_rfl; exact Nat.sub_le _ _) (by omega)

theorem weighted_le (q : ℕ) : weighted q ≤ (2*q-1) * paths q := by
  unfold weighted
  split
  · exact total_lift_le q
  · exact le_rfl

theorem weighted_bound (q : ℕ) : total liftPrice q ≤ weighted q := by
  unfold weighted
  split
  · exact le_rfl
  · exact total_lift_le q

theorem weighted_small :
    weighted 1 = 1 ∧ weighted 2 = 5 ∧ weighted 3 = 27 ∧ weighted 4 = 131 := by decide

theorem weighted_split : FitsSplit weighted := by
  intro a b ha hb
  by_cases h : a+b ≤ 4
  · have h₁ : a ≤ 3 := by omega
    have h₂ : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> decide
  have he : weighted (a+b) = (2*(a+b)-1) * paths (a+b) := by rw [weighted, ite_eq_right h]
  rw [he]
  have hu : weighted a ≤ (2*(a+b)-1) * paths a :=
    (weighted_le a).trans (Nat.mul_le_mul_right _ (by omega))
  have hv : weighted b ≤ (2*(a+b)-1) * paths b :=
    (weighted_le b).trans (Nat.mul_le_mul_right _ (by omega))
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu hv) (Nat.mul_le_mul_left b hu))
    (Nat.mul_le_mul_left b hu)).trans (by
      exact FitsSplit.mul paths_split (2*(a+b)-1) a b ha hb)

theorem price_growth {a : ℕ} (ha : 5 ≤ a) : 4*a*(2*a-1) ≤ 3^a+1 := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ]
    have h₁ := Nat.sub_add_cancel (show 1 ≤ 2*n by omega)
    have h₂ := Nat.sub_add_cancel (show 1 ≤ 2*(n+1) by omega)
    nlinarith [congrArg (fun x => n*x) h₁, congrArg (fun x => n*x) h₂]

theorem real_cost (a : ℕ) : 4*a*weighted a ≤ paths (2*a) := by
  by_cases h : a ≤ 4
  · interval_cases a <;> decide
  rw [two_mul,paths_add]
  calc
    _ ≤ 4*a*((2*a-1)*paths a) := Nat.mul_le_mul_left _ (weighted_le a)
    _ = 4*a*(2*a-1)*paths a := (mul_assoc _ _ _).symm
    _ ≤ (3^a+1)*paths a := Nat.mul_le_mul_right _ (price_growth (by omega))
    _ = _ := by rw [← paths_eq]; ring

end FlatteningBorderRank.Paths
