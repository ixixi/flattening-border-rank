module

public import FlatteningBorderRank.Algebra.CapMoments

/-! # Fixed-node quadratic increments in the analytic chart -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

variable {k d : ℕ}

theorem capHigh_top_second (hk : 2 ≤ k) :
    CapSecond (fun t => capHigh k t (optNodes k,0) (k+1)) (capE k) := by
  have hs := CapSecond.sum (s := univ) (fun j _ =>
    (capWeight_second hk j).mul (CapSecond.const (optNodes k j ^ (k+1))))
  have he (j) : (V k/2 - optNodes k j ^ 2) * (nodeDen (optNodes k) j)⁻¹ *
      optNodes k j ^ (k+1) = V k/2 * ((nodeDen (optNodes k) j)⁻¹ * optNodes k j ^ (k+1)) -
        (nodeDen (optNodes k) j)⁻¹ * optNodes k j ^ (k+3) := by
    rw [show k+3 = k+1+2 by omega, pow_add _ (k+1)]
    ring
  simp only [mul_zero, add_zero, he, sum_sub_distrib, ← mul_sum, capMoment_four hk,
    nodeMoment_succ hk (node_injective (optNodes_den hk)) (optNodes_center hk),
    optNodes_sq hk] at hs
  simp only [capHigh, Nat.succ_ne_self, ite_false, Nat.sub_self, pow_zero, one_mul,
    capCenter_eq (optNodes_center hk)]
  convert hs using 1
  ring

theorem capHigh_base_top (hk : 2 ≤ k) :
    capHigh k 0 (optNodes k,0) (k+1) = V k / 2 := by
  rw [capHigh_zero hk (x := (optNodes k,0)) (node_injective (optNodes_den hk))]
  simp [capLow, capPhase_top, capCenter_eq (optNodes_center hk), V]

theorem capHigh_base_first (hk : 2 ≤ k) :
    capHigh k 0 (optNodes k,0) k = 0 := by
  rw [capHigh, ite_eq_left rfl]
  refine sum_eq_zero fun j _ => ?_
  suffices capRest k 0 (optNodes k,0) j = 0 by rw [this, zero_mul]
  unfold capRest
  refine sum_eq_zero fun m hm => ?_
  have := mem_range.mp hm
  by_cases h : m = k-2
  · rw [h, capLow_base hk, zero_mul, zero_mul]
  · rw [zero_pow (by omega : k-2-m ≠ 0), mul_zero]

theorem capHigh_base_later (_hk : 2 ≤ k) {m : ℕ} (hm : k+1 < m) :
    capHigh k 0 (optNodes k,0) m = 0 := by
  simp [capHigh, show m ≠ k by omega, zero_pow (by omega : m-(k+1) ≠ 0)]

theorem capG_second (hk : 2 ≤ k) (d : ℕ) {j : Fin k}
    (hj : |nodeDen (optNodes k) j| = 1) :
    CapSecond (fun t => capG d k t (optNodes k,0) j)
      (-(V k/2 + ((d:ℝ)/2-1) * optNodes k j ^ 2)) := by
  have hs := ((CapSecond.const 1).sub ((capWeight_second hk j).pow 2 |>.mul
    (((CapSecond.const 1).add (CapSecond.square.mul
      (CapSecond.const (optNodes k j ^ 2)))).pow d))).div_const 2
  simp only [capWeight_base hk, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, zero_add, one_mul, one_pow] at hs
  simp only [capG, capCenter_eq (optNodes_center hk)]
  convert hs using 1
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hj with h | h <;> rw [h] <;> ring

theorem capLayer_second (hk : 2 ≤ k) {m : ℕ} (hm : k ≤ m) :
    CapSecond (fun t =>
      t^2 * capHigh k t (optNodes k,0) m ^ 2 -
        2 * capPhase k 0 m * capHigh k t (optNodes k,0) m)
      ((if m = k+1 then (V k/2)^2 + 2*capE k else 0) +
       (if m = k+3 then -2 * ((V k/2)^2 - capE k) else 0)) := by
  have hs := CapSecond.sq_mul ((capHigh_continuous (optNodes k,0) m).pow 2).continuousAt
  simp only [Pi.pow_apply] at hs
  have hp : capPhase k 0 (k+1) = -1 := by
    rw [show k+1 = k-1+2 by omega, capPhase_two, capPhase_top]
    norm_num
  by_cases h₁ : m = k+1
  · subst m
    have h := hs.sub ((CapSecond.const (-2)).mul (capHigh_top_second hk))
    simp only [capHigh_base_top hk] at h
    simp only [hp, ite_true, show k+1 ≠ k+3 by omega, ite_false, add_zero]
    convert h using 1
    · funext t; ring
    · ring
  have hz : capHigh k 0 (optNodes k,0) m = 0 := by
    rcases hm.eq_or_lt with rfl | h
    · exact capHigh_base_first hk
    · exact capHigh_base_later hk (by omega)
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at hs
  rw [ite_eq_right h₁, zero_add]
  by_cases h₂ : m = k ∨ m = k+2
  · have ha : capPhase k 0 m = 0 := by
      rcases h₂ with rfl | rfl <;> simp [capPhase_next hk, capPhase_two]
    simp only [ha, mul_zero, zero_mul, sub_zero, ite_eq_right (by omega : m ≠ k+3)]
    exact hs
  let R (t : ℝ) := ∑ j, capWeight k t (optNodes k,0) j * optNodes k j ^ m
  have hR : ContinuousAt R 0 := by unfold R capWeight scaledWeight; fun_prop
  have he (t : ℝ) : capHigh k t (optNodes k,0) m = t^(m-(k+1)) * R t := by
    simp only [capHigh, ite_eq_right (by omega : m ≠ k), capCenter_eq (optNodes_center hk), R]
  by_cases h₃ : m = k+3
  · have hH : CapSecond (fun t => capHigh k t (optNodes k,0) m) ((V k/2)^2-capE k) := by
      have h0 : R 0 = (V k/2)^2-capE k := by
        simp only [R, h₃, capWeight_base hk, capMoment_four hk]
      simp only [he, show m-(k+1) = 2 by omega, ← h0]
      exact CapSecond.sq_mul hR
    have h := hs.sub ((CapSecond.const (2 * capPhase k 0 m)).mul hH)
    rw [ite_eq_left h₃]
    have ha : capPhase k 0 m = 1 := by
      rw [show m = k+1+2 by omega, capPhase_two, hp, neg_neg]
    convert h using 1
    rw [ha]
    ring
  · have hH : CapSecond (fun t => capHigh k t (optNodes k,0) m) 0 := by
      simp only [he]
      exact CapSecond.high (by omega) hR
    simpa only [ite_eq_right h₃, zero_mul, mul_zero, add_zero, sub_zero] using
      hs.sub ((CapSecond.const (2 * capPhase k 0 m)).mul hH)

/-- Contribution from the high layers with the nodes and low layers
fixed at their limiting values. -/
def capFixed (d k : ℕ) : ℝ :=
  ↑(d.choose (k+1)) * ((V k/2)^2 + 2*capE k) -
  2 * ↑(d.choose (k+3)) * ((V k/2)^2 - capE k)

theorem capL_second (hk : 2 ≤ k) (d : ℕ) :
    CapSecond (fun t => capL d k t (optNodes k,0)) (capFixed d k) := by
  let s := (range (d+1)).filter (k ≤ ·)
  have he (a : ℕ) (ha : k ≤ a) (b : ℝ) :
      (∑ m ∈ s, ↑(d.choose m) * (if m = a then b else 0)) = ↑(d.choose a) * b := by
    by_cases h : a ≤ d
    · have hs : a ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩
      simp [mul_ite, hs]
    · have hs : a ∉ s := fun hm => h (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1))
      simp [mul_ite, hs, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  have h := CapSecond.sum (s := s) (fun m hm =>
    (CapSecond.const (d.choose m : ℝ)).mul (capLayer_second hk (mem_filter.mp hm).2))
  simp only [zero_mul, zero_add, mul_add, sum_add_distrib,
    he _ (by omega : k ≤ k+1), he _ (by omega : k ≤ k+3)] at h
  simp only [capL, optNodes_center hk, zero_pow (by decide : 2 ≠ 0), zero_div,
    mul_zero, add_zero, Prod.snd_zero]
  convert h using 1
  unfold capFixed
  ring

end FlatteningBorderRank.RealExample
end
end
