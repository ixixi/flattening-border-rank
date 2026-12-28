module

public import FlatteningBorderRank.Algebra.JacobiEstimate
public import Mathlib.NumberTheory.ZetaValues

/-! # Cubic convergence of the endpoint ratio

The finite odd-frequency sums are evaluated by subtracting their even
parts from the ordinary Basel sums. The error estimate for the scalar
equation then gives the sharp coefficient 8/π².
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Real
open scoped Topology

theorem jacFreq_tendsto : Tendsto jacFreq atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  unfold jacFreq
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem jacOdd_sum (m : ℕ) :
    ∑ i ∈ range (2*m), 1 / (i:ℝ)^2 =
      (∑ i ∈ range m, 1 / (i:ℝ)^2) / 4 + ∑ i ∈ range m, 1 / jacFreq i ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n := m), sum_range_succ (n := m)]
    unfold jacFreq
    push_cast
    ring

theorem jacOdd_limit :
    Tendsto (fun m => ∑ i ∈ range m, 1 / jacFreq i ^ 2) atTop (𝓝 (π^2/8)) := by
  have h : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ 2*m; omega) tendsto_id
  have ht := hasSum_zeta_two.tendsto_sum_nat
  rw [show π^2/8 = π^2/6 - (π^2/6)/4 by ring]
  apply ((ht.comp h).sub (ht.div_const 4)).congr
  intro m
  simp only [Function.comp_apply, jacOdd_sum, add_sub_cancel_left]

theorem jacWeightSum_limit : Tendsto jacWeightSum atTop (𝓝 (-π^2/32)) := by
  have ht : Tendsto (fun m => jacFreq m - 2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_ge_atTop 1] with m hm
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    unfold jacFreq
    linarith
  rw [show -π^2/32 = (-(0 + 0)/4 - π^2/8)/4 by ring]
  exact (((((ht.const_div_atTop 1).add (jacFreq_tendsto.const_div_atTop 1)).neg.div_const 4).sub
    jacOdd_limit).div_const 4).congr (fun m => (jacWeightSum_eq m).symm)

theorem jacTail_limit :
    Tendsto (fun m => jacFreq m ^ 3 * jacTail m) atTop (𝓝 1) := by
  have ht : Tendsto (fun m => jacFreq m ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp jacFreq_tendsto
  have h := (ht.const_div_atTop 4).const_sub 1
  have hh := h.inv₀ (by norm_num)
  rw [sub_zero, inv_one] at hh
  apply hh.congr
  intro m
  have hf := jacFreq_pos m
  have hn := jacFreq_sq_ne m
  unfold jacTail
  rw [show 1 - 4 / jacFreq m ^ 2 = (jacFreq m ^ 2-4) / jacFreq m ^ 2 by field_simp]
  field_simp

theorem jacTail_error_limit :
    Tendsto (fun m : ℕ => (m:ℝ) * (4 * jacTail m) / 3) atTop (𝓝 0) := by
  have ht : Tendsto (fun m => jacFreq m ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp jacFreq_tendsto
  have hu := ((jacTail_limit.mul_const 4).div_const 3).div_atTop ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have h := jacTail_pos hm
    positivity
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hf := jacFreq_pos m
    have hp := jacTail_pos hm
    have h : (m:ℝ) ≤ jacFreq m := by
      unfold jacFreq
      linarith [Nat.cast_nonneg (α := ℝ) m]
    calc
      _ ≤ jacFreq m * (4 * jacTail m) / 3 := by gcongr
      _ = _ := by field_simp

theorem jacTail_ratio_limit :
    Tendsto (fun m => jacTail m / jacParam (jacA m)) atTop (𝓝 (π^2/32)) := by
  have h := jacWeightSum_limit.neg
  rw [show -(-π^2/32) = π^2/32 by ring] at h
  have h' := h.add jacTail_error_limit
  rw [add_zero] at h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h h'
  · exact (eventually_ge_atTop 1).mono fun _ hm => (jacTail_squeeze hm).1
  · exact (eventually_ge_atTop 1).mono fun _ hm => (jacTail_squeeze hm).2

theorem jacParam_asymptotic :
    Tendsto (fun m => jacFreq m ^ 3 * jacParam (jacA m)) atTop (𝓝 (32/π^2)) := by
  have ht := jacTail_limit.div jacTail_ratio_limit (by positivity)
  rw [show 1 / (π^2/32) = 32/π^2 by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp := jacTail_pos hm
  have hu := jacA_param_pos hm
  simp only [Pi.div_apply]
  field_simp

theorem jacParam_limit : Tendsto (fun m => jacParam (jacA m)) atTop (𝓝 0) := by
  have ht : Tendsto (fun m => jacFreq m ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp jacFreq_tendsto
  apply (jacParam_asymptotic.div_atTop ht).congr
  intro m
  have hf := jacFreq_pos m
  field_simp

theorem jacA_limit : Tendsto jacA atTop (𝓝 (1/2)) := by
  have ht := ((jacParam_limit.const_sub 1).sqrt).div_const 2
  rw [sub_zero, Real.sqrt_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have ha := (jacA_mem hm).1
  rw [jacParam, show 1-(1-4*jacA m^2) = (2*jacA m)^2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

/-- Sharp correction to the endpoint ratio for k = 2m+2 products. -/
theorem jacA_asymptotic :
    Tendsto (fun m : ℕ => (2*(m:ℝ)+1)^3 * (1/2-jacA m)) atTop (𝓝 (8/π^2)) := by
  have hd := ((jacA_limit.const_mul 2).const_add 1).const_mul 2
  have ht := jacParam_asymptotic.div hd (by norm_num)
  rw [show 32/π^2 / (2 * (1 + 2 * (1/2))) = 8/π^2 by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have ha := (jacA_mem hm).1
  simp only [Pi.div_apply]
  unfold jacParam jacFreq
  field_simp
  ring

end FlatteningBorderRank.RealExample
