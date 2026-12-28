module

public import FlatteningBorderRank.Algebra.CapLayer

/-! # Two symmetries of the regular finite-cap equations -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

variable {k : ℕ} {x : CapVars k}

theorem capCenter_rev (y : Fin k → ℝ) (j : Fin k) :
    capCenter (fun i => -y i.rev) j = -capCenter y j.rev := by
  have h : (∑ i : Fin k, y i.rev) = ∑ i, y i := Equiv.sum_comp Fin.revPerm y
  simp only [capCenter, sum_neg_distrib, h, neg_div]
  ring

theorem capRev_inj (hi : Function.Injective x.1) :
    Function.Injective (capRev k x).1 := by
  intro i j he
  exact Fin.revPerm.injective (hi (neg_inj.mp he))

theorem capLow_flip {m : ℕ} (hm : m < k) (x : CapVars k) :
    capLow k (capFlip k x) m = (-1 : ℝ)^(k-1-m) * capLow k x m := by
  have h : (-1 : ℝ)^(m+(k-1)) = (-1 : ℝ)^(k-1-m) := by
    rw [show m+(k-1) = 2*m+(k-1-m) by omega, pow_add, pow_mul, neg_sq]; norm_num
  simp only [capFlip, capLow, capPhase_neg, h, dite_eq_left hm, mul_add]

theorem capWeight_flip (t : ℝ) (x : CapVars k) :
    capWeight k (-t) (capFlip k x) = capWeight k t x := by
  funext j
  unfold capWeight scaledWeight
  refine sum_congr rfl fun m hm => ?_
  have h : ((-1 : ℝ)^(k-1-m))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [capLow_flip (mem_range.mp hm), neg_pow]
  change _ * (Lagrange.basis univ (capCenter x.1) j).coeff m * _ = _
  linear_combination capLow k x m * (Lagrange.basis univ (capCenter x.1) j).coeff m *
    t^(k-1-m) * h

theorem capWeight_rev (t : ℝ) (hi : Function.Injective x.1) (j : Fin k) :
    capWeight k (-t) (capRev k x) j = (-1 : ℝ)^(k-1) * capWeight k t x j.rev := by
  have h : (fun i : Fin k => (-1 : ℝ)^(k-1) * capWeight k t x i.rev) =
      capWeight k (-t) (capRev k x) := by
    refine capWeight_unique (capCenter_inj (capRev_inj hi)) fun m hm => ?_
    have he : (-1 : ℝ)^(k-1) * (-1 : ℝ)^m = (-1 : ℝ)^(k-1-m) := by
      rw [← pow_add, show k-1+m = 2*m+(k-1-m) by omega, pow_add, pow_mul, neg_sq]; norm_num
    calc
      _ = ((-1 : ℝ)^(k-1) * (-1 : ℝ)^m) * ∑ i, capWeight k t x i * capCenter x.1 i ^ m := by
        rw [← Equiv.sum_comp Fin.revPerm (fun i => capWeight k t x i * capCenter x.1 i ^ m),
          mul_sum]
        exact sum_congr rfl fun i _ => by
          simp only [capRev, capCenter_rev, Fin.revPerm_apply]
          rw [neg_pow (capCenter x.1 i.rev)]
          ring
      _ = _ := by
        rw [he, capWeight, capMoments (capCenter_inj hi) t hm, neg_pow]
        have hf : capLow k (capRev k x) m = capLow k x m := rfl
        rw [hf]
        ring
  exact (congrFun h j).symm

theorem capHigh_continuous (x : CapVars k) (m : ℕ) :
    Continuous (fun t => capHigh k t x m) := by
  unfold capHigh
  split_ifs
  · unfold capRest
    fun_prop
  · unfold capWeight scaledWeight
    fun_prop

theorem capHigh_flip (hk : 2 ≤ k) (t : ℝ) (hi : Function.Injective x.1)
    {m : ℕ} (hm : k ≤ m) :
    capHigh k (-t) (capFlip k x) m = (-1 : ℝ)^(m+(k-1)) * capHigh k t x m := by
  have he : (-1 : ℝ)^(m+(k-1)) = (-1 : ℝ)^(m-(k-1)) := by
    rw [show m+(k-1) = 2*(k-1)+(m-(k-1)) by omega, pow_add, pow_mul, neg_sq]; norm_num
  have heq (r : ℝ) (hr : r ≠ 0) :
      capHigh k (-r) (capFlip k x) m = (-1 : ℝ)^(m+(k-1)) * capHigh k r x m := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    rw [← neg_sq r, ← capHigh_factor hk _ (x := capFlip k x) hi hm,
      neg_sq, mul_left_comm, ← capHigh_factor hk _ hi hm, capWeight_flip, neg_pow, he, mul_assoc]
    rfl
  rcases eq_or_ne t 0 with rfl | ht
  · exact tendsto_nhds_unique_of_eventuallyEq
      (((capHigh_continuous (capFlip k x) m).comp continuous_neg).continuousAt.tendsto.mono_left
        (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      ((continuous_const.mul (capHigh_continuous x m)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun r hr => heq r hr)
  · exact heq t ht

theorem capHigh_rev (hk : 2 ≤ k) (t : ℝ) (hi : Function.Injective x.1)
    {m : ℕ} (hm : k ≤ m) :
    capHigh k (-t) (capRev k x) m = capHigh k t x m := by
  have heq (r : ℝ) (hr : r ≠ 0) : capHigh k (-r) (capRev k x) m = capHigh k r x m := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    rw [← neg_sq r, ← capHigh_factor hk _ (capRev_inj hi) hm, neg_sq,
      ← capHigh_factor hk _ hi hm, mul_sum,
      ← Equiv.sum_comp Fin.revPerm (fun j => capWeight k r x j * capCenter x.1 j ^ m), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [capWeight_rev r hi]
    simp only [capRev, capCenter_rev, Fin.revPerm_apply]
    rw [neg_pow r, neg_pow (capCenter x.1 j.rev)]
    have hs : (-1 : ℝ)^(m-(k-1)) * (-1 : ℝ)^(k-1) * (-1 : ℝ)^m = 1 := by
      rw [← pow_add, ← pow_add, show m-(k-1)+(k-1)+m = 2*m by omega, pow_mul]
      norm_num
    linear_combination r^(m-(k-1)) * capWeight k r x j.rev * capCenter x.1 j.rev ^ m * hs
  rcases eq_or_ne t 0 with rfl | ht
  · exact tendsto_nhds_unique_of_eventuallyEq
      (((capHigh_continuous (capRev k x) m).comp continuous_neg).continuousAt.tendsto.mono_left
        (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      ((capHigh_continuous x m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r hr => heq r hr)
  · exact heq t ht

theorem capL_flip (hk : 2 ≤ k) (d : ℕ) (t : ℝ) (hi : Function.Injective x.1) :
    capL d k (-t) (capFlip k x) = capL d k t x := by
  unfold capL
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [capHigh_flip hk t hi (mem_filter.mp hm).2]
  simp only [capFlip, capPhase_neg, neg_sq]
  rcases neg_one_pow_eq_or ℝ (m+(k-1)) with h | h <;> rw [h] <;> ring

theorem capG_flip (_hk : 2 ≤ k) (d : ℕ) (t : ℝ) (_hi : Function.Injective x.1) (j : Fin k) :
    capG d k (-t) (capFlip k x) j = capG d k t x j := by
  rw [capG, capWeight_flip, neg_sq]
  rfl

theorem capL_rev (hk : 2 ≤ k) (d : ℕ) (t : ℝ) (hi : Function.Injective x.1) :
    capL d k (-t) (capRev k x) = capL d k t x := by
  unfold capL
  have hs : (∑ i : Fin k, x.1 i.rev) = ∑ i, x.1 i := Equiv.sum_comp Fin.revPerm x.1
  congr 1
  · refine sum_congr rfl fun m hm => ?_
    rw [capHigh_rev hk t hi (mem_filter.mp hm).2, neg_sq]
    rfl
  · simp only [capRev, sum_neg_distrib, hs, neg_sq]

theorem capG_rev (_hk : 2 ≤ k) (d : ℕ) (t : ℝ) (hi : Function.Injective x.1) (j : Fin k) :
    capG d k (-t) (capRev k x) j = capG d k t x j.rev := by
  rw [capG, capG, capWeight_rev t hi]
  simp only [capRev, capCenter_rev, neg_sq, mul_pow]
  rcases neg_one_pow_eq_or ℝ (k-1) with h | h <;> rw [h] <;> ring

end FlatteningBorderRank.RealExample
end
end
