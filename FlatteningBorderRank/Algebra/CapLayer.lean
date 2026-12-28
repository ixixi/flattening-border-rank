module

public import FlatteningBorderRank.Algebra.CapAnalytic

/-! # Low moments, regular high layers and the zero-step objective -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

variable {d k : ℕ} {y b : Fin k → ℝ} {t : ℝ} {x : CapVars k}

theorem capMoments (hi : Function.Injective y) {f : ℕ → ℝ} (t : ℝ)
    {m : ℕ} (hm : m < k) :
    ∑ j, scaledWeight y f t j * y j ^ m = f m * t^(k-1-m) := by
  simp only [scaledWeight, sum_mul]
  rw [sum_comm]
  have h (r : ℕ) :
      (∑ j, f r * (Lagrange.basis univ y j).coeff r * t^(k-1-r) * y j ^ m) =
        if m = r then f m * t^(k-1-m) else 0 := by
    calc
      _ = f r * t^(k-1-r) * ∑ j, (Lagrange.basis univ y j).coeff r * y j ^ m := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [nodeBasis_exact hi hm]; split <;> simp_all
  simp [h, hm]

theorem capWeight_unique (hi : Function.Injective y) {f : ℕ → ℝ}
    (hm : ∀ m < k, ∑ j, b j * y j ^ m = f m * t^(k-1-m)) :
    b = scaledWeight y f t := by
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
  intro i
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, capMoments hi t i.isLt, hm _ i.isLt,
    sub_self]

theorem capWeight_split (hk : 2 ≤ k) (t : ℝ) (hi : Function.Injective x.1) (j : Fin k) :
    capWeight k t x j = capLow k x (k-1) * (nodeDen x.1 j)⁻¹ + t * capRest k t x j := by
  unfold capWeight scaledWeight capRest
  rw [show range k = range ((k-1)+1) by rw [Nat.sub_add_cancel (by omega)],
    sum_range_succ, nodeBasis_top (capCenter_inj hi), capCenter_den, Nat.sub_self, pow_zero,
    mul_one, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have := mem_range.mp hr
  rw [show k-1-r = k-2-r + 1 by omega, pow_succ]
  ring

theorem capHigh_factor (hk : 2 ≤ k) (t : ℝ) (hi : Function.Injective x.1)
    {m : ℕ} (hm : k ≤ m) :
    t^(m-(k-1)) * (∑ j, capWeight k t x j * capCenter x.1 j ^ m) =
      t^2 * capHigh k t x m := by
  rw [capHigh]
  split
  · next h =>
    subst m
    rw [show k-(k-1) = 1 by omega, pow_one]
    simp only [capWeight_split hk t hi, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    have hz := nodeMoment_k hk (capCenter_inj hi) (capCenter_sum hk x.1)
    simp only [capCenter_den] at hz
    rw [hz]
    ring
  · next h =>
    rw [show m-(k-1) = 2+(m-(k+1)) by omega, pow_add, mul_assoc]

theorem capWeight_zero (hk : 2 ≤ k) (hi : Function.Injective x.1) (j : Fin k) :
    capWeight k 0 x j = capLow k x (k-1) * (nodeDen x.1 j)⁻¹ := by
  rw [capWeight_split hk 0 hi, zero_mul, add_zero]

theorem capHigh_zero (hk : 2 ≤ k) (hi : Function.Injective x.1) :
    capHigh k 0 x (k+1) = capLow k x (k-1) * ((∑ i, capCenter x.1 i ^ 2) / 2) := by
  have hz := nodeMoment_succ hk (capCenter_inj hi) (capCenter_sum hk x.1)
  simp only [capCenter_den] at hz
  simp only [capHigh, Nat.succ_ne_self, ite_false, Nat.sub_self, pow_zero, one_mul,
    capWeight_zero hk hi, mul_assoc, ← mul_sum, hz]

theorem capLow_top (hk : 2 ≤ k) (v : Fin k → ℝ) (y : Fin k → ℝ) :
    capLow k (y,v,0) (k-1) = 1 + v ⟨k-1, by omega⟩ := by
  simp [capLow, capPhase_top, show k-1 < k by omega]

theorem capG_zero_eps (hk : 2 ≤ k) (d : ℕ) (hi : Function.Injective y) (v : Fin k → ℝ)
    (j : Fin k) :
    capG d k 0 (y,v,0) j = (1 - ((1+v ⟨k-1, by omega⟩) * (nodeDen y j)⁻¹)^2) / 2 := by
  simp [capG, capWeight_zero hk (x := (y,v,0)) hi, capLow_top hk]

theorem capL_zero_eps (hk : 2 ≤ k) (hkd : k < d) (hi : Function.Injective y)
    (v : Fin k → ℝ) :
    capL d k 0 (y,v,0) = ↑(d.choose (k+1)) * (1 + v ⟨k-1,by omega⟩) *
      (∑ i, capCenter y i ^ 2) + ↑(d.choose (k+1)) * ((∑ i, y i)^2 / (k : ℝ)) := by
  unfold capL
  rw [sum_eq_single (k+1)]
  · rw [capHigh_zero hk (x := (y,v,0)) hi, capLow_top hk]
    have he : capPhase k 0 (k+1) = -1 := by
      rw [show k+1 = k-1+2 by omega, capPhase_two, capPhase_top]
      norm_num
    simp only [he]
    ring
  · intro m hm hn
    have := (mem_filter.mp hm).2
    by_cases h : m = k
    · subst m
      simp [capPhase_next hk]
    · have ha : capHigh k 0 (y,v,0) m = 0 := by
        simp [capHigh, h, zero_pow (show m-(k+1) ≠ 0 by omega)]
      simp [ha]
  · intro h
    exact False.elim (h (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩))

theorem capL_zero (hk : 2 ≤ k) (hkd : k < d) (hi : Function.Injective y) :
    capL d k 0 (y,0) = ↑(d.choose (k+1)) * ∑ i, y i ^ 2 := by
  rw [show (0 : (Fin k → ℝ) × ℝ) = (0,0) from rfl, capL_zero_eps hk hkd hi]
  simp only [Pi.zero_apply, add_zero, mul_one, ← mul_add, capCenter_sq hk]

theorem capG_zero (hk : 2 ≤ k) (d : ℕ) (hi : Function.Injective y) (j : Fin k) :
    capG d k 0 (y,0) j = (1 - (nodeDen y j)⁻¹ ^ 2) / 2 := by
  rw [show (0 : (Fin k → ℝ) × ℝ) = (0,0) from rfl, capG_zero_eps hk d hi]
  simp

end FlatteningBorderRank.RealExample
end
end
