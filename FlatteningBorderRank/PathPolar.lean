module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # Two finite differences for paths through commuting sites -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Finset

variable {I J R : Type}

def sign (s t : Finset I) : ℤ := (-1) ^ (s.card - t.card)

def diff [AddCommGroup R] (s : Finset I) (f : Finset I → R) : R :=
  ∑ t ∈ s.powerset, sign s t • f t

theorem diff_insert [DecidableEq I] [AddCommGroup R] {s : Finset I} {i : I} (hi : i ∉ s)
    (f : Finset I → R) :
    diff (insert i s) f = diff s (fun t => f (insert i t) - f t) := by
  rw [diff, diff, sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have h := mem_powerset.mp ht
  have hm := card_le_card h
  simp only [sign, card_insert_of_notMem hi, card_insert_of_notMem (notMem_mono h hi),
    Nat.succ_sub hm, Nat.add_sub_add_right, pow_succ, mul_neg_one, neg_smul, smul_sub]
  exact (sub_eq_neg_add _ _).symm

theorem diff_power [Ring R] (s : Finset I) (f : I → R)
    (hc : (↑s : Set I).Pairwise (Function.onFun Commute f))
    (n : ℕ) (hn : n ≤ s.card) :
    diff s (fun t => (∑ i ∈ t, f i)^n) =
      if n = s.card then n.factorial • s.noncommProd f hc else 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    have : n = 0 := by simpa using hn
    subst n
    simp [diff, sign]
  | @insert i s hi ih =>
    have hc' : (↑s : Set I).Pairwise (Function.onFun Commute f) :=
      hc.mono (coe_subset.mpr (subset_insert _ _))
    rw [card_insert_of_notMem hi] at hn ⊢
    rw [diff_insert hi]
    have hh : ∀ t ∈ s.powerset, (∑ j ∈ insert i t, f j)^n - (∑ j ∈ t, f j)^n =
        ∑ k ∈ range n, (∑ j ∈ t, f j)^k * f i^(n-k) * (n.choose k : R) := by
      intro t ht
      have ht' := mem_powerset.mp ht
      have he : Commute (∑ j ∈ t, f j) (f i) :=
        Commute.sum_left _ _ _ (fun j hj => hc (mem_insert_of_mem (ht' hj))
          (mem_insert_self _ _) (by rintro rfl; exact hi (ht' hj)))
      rw [sum_insert (notMem_mono ht' hi), add_comm, he.add_pow, sum_range_succ]
      simp
    calc
      _ = ∑ k ∈ range n, diff s (fun t => (∑ j ∈ t, f j)^k) * f i^(n-k) *
          (n.choose k : R) := by
        unfold diff
        simp only [sum_mul, smul_mul_assoc]
        rw [sum_comm]
        refine sum_congr rfl fun t ht => ?_
        rw [hh t ht, Finset.smul_sum]
      _ = _ := by
        by_cases he : n = s.card + 1
        · subst n
          rw [ite_eq_left rfl, sum_range_succ]
          have hv : ∀ k ∈ range s.card,
              diff s (fun t => (∑ j ∈ t, f j)^k) = 0 := by
            intro k hk
            have h := mem_range.mp hk
            rw [ih hc' k h.le, ite_eq_right h.ne]
          rw [sum_eq_zero (fun k hk => by rw [hv k hk, zero_mul, zero_mul]),
            zero_add, ih hc' _ le_rfl, ite_eq_left rfl, Nat.add_sub_cancel_left, pow_one,
            noncommProd_insert_of_notMem' _ _ _ _ hi, Nat.factorial_succ]
          rw [show (s.card+1).choose s.card = s.card+1 from
            by simp]
          rw [smul_mul_assoc, ← nsmul_eq_mul', ← smul_smul]
        · rw [ite_eq_right he]
          refine sum_eq_zero fun k hk => ?_
          have h : k < s.card := by have := mem_range.mp hk; omega
          rw [ih hc' k h.le, ite_eq_right h.ne, zero_mul, zero_mul]

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem diff_pow_prod (s : Finset I) (f : I → K) :
    diff s (fun t => (∑ i ∈ t, f i)^s.card) = (s.card.factorial : K) * ∏ i ∈ s, f i := by
  rw [diff_power _ _ (fun _ _ _ _ _ => Commute.all _ _) _ le_rfl,
    ite_eq_left rfl, noncommProd_eq_prod, nsmul_eq_mul]

theorem diff_swap (s : Finset I) (u : Finset J) (f : I → J → K) (h : s.card ≤ u.card) :
    diff u (fun b => ∏ i ∈ s, ∑ j ∈ b, f i j) =
      if s.card = u.card then diff s (fun t => ∏ j ∈ u, ∑ i ∈ t, f i j) else 0 := by
  have hn : (s.card.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hn
  have he : (s.card.factorial : K) * diff u (fun b => ∏ i ∈ s, ∑ j ∈ b, f i j) =
      diff s (fun t => diff u (fun b => (∑ j ∈ b, ∑ i ∈ t, f i j)^s.card)) := by
    rw [diff, mul_sum]
    simp only [mul_smul_comm, ← diff_pow_prod]
    simp only [diff, Finset.smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun b _ => ?_
    rw [sum_comm, smul_comm]
  rw [he]
  by_cases ha : s.card = u.card
  · rw [ite_eq_left ha, ha]
    simp only [diff_pow_prod]
    simp only [diff, mul_sum, mul_smul_comm]
  · have hz : ∀ t : Finset I, diff u (fun b => (∑ j ∈ b, ∑ i ∈ t, f i j)^s.card) = 0 :=
      fun t => by
        rw [diff_power u (fun j => ∑ i ∈ t, f i j) (fun _ _ _ _ _ => Commute.all _ _) _ h,
          ite_eq_right ha]
    simp only [hz, ite_eq_right ha, mul_zero]
    simp [diff]

end FlatteningBorderRank.Paths
