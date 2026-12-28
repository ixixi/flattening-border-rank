module

public import FlatteningBorderRank.Algebra.JacobiOperator

/-! # Primitives and alternating signs at the Chebyshev extrema

Each odd frequency admits a polynomial primitive normalized to vanish at
one. At parameter one half, only the highest frequency is present. At each
interior test point its value has the prescribed strict sign even after
subtracting any quantity between zero and the total integral.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

variable {m : ℕ}

theorem jacFreq_sq_gt (hm : 1 ≤ m) : 4 < jacFreq m ^ 2 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold jacFreq
  nlinarith

theorem jacFreq_sq_ne (i : ℕ) : jacFreq i ^ 2 - 4 ≠ 0 := by
  cases i with
  | zero => norm_num [jacFreq]
  | succ i => exact (sub_pos.mpr (jacFreq_sq_gt (by omega : 1 ≤ i+1))).ne'

/-- Integrating the product of X²−1 with a second-kind Chebyshev polynomial. -/
theorem jacPrimitive_deriv (i : ℕ) : derivative (jacPrimitive i) = -((X^2-1) * jacU i) := by
  apply Polynomial.funext
  intro t
  have ht := congrArg (eval t) (jacU_deriv i)
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C] at ht
  simp only [jacPrimitive, derivative_mul, map_add, derivative_sub,
    derivative_one, derivative_X_pow, jacT_deriv, derivative_C, derivative_X, eval_add,
    eval_mul, eval_neg, eval_sub, eval_pow, eval_X, eval_C, eval_zero, eval_one]
  norm_num
  have hn := (jacFreq_pos i).ne'
  have hd := jacFreq_sq_ne i
  field_simp
  linear_combination 2 * t * ht

theorem jacPrimitive_one (i : ℕ) : eval 1 (jacPrimitive i) = 0 := by
  simp [jacPrimitive, jacT]

theorem jacPrimitive_neg_one (i : ℕ) :
    eval (-1) (jacPrimitive i) = 4 / (jacFreq i * (jacFreq i ^ 2 - 4)) := by
  simp only [jacPrimitive, jacT, eval_mul, eval_C, eval_add, eval_sub, eval_one, eval_pow,
    eval_X, Chebyshev.T_eval_neg_one, Int.negOnePow_two_mul_add_one]
  norm_num
  have hn := (jacFreq_pos i).ne'
  have hd := jacFreq_sq_ne i
  field_simp
  ring

theorem jacI_one (m : ℕ) (a : ℝ) : eval 1 (jacI m a) = 0 := by
  simp [jacI, eval_finsetSum, jacPrimitive_one]

/-- A scalar balancing equation with no root evaluations. -/
theorem jacI_scalar (m : ℕ) (a : ℝ) :
    eval (-1) (jacI m a) = ((2:ℝ)^(2*m))⁻¹ * 4 *
      ∑ i ∈ range (m+1), jacC m (jacParam a) i / (jacFreq i * (jacFreq i ^ 2 - 4)) := by
  rw [jacI, eval_C_mul, eval_finsetSum, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_C_mul, jacPrimitive_neg_one]
  ring

theorem jacI_half_poly (m : ℕ) :
    jacI m (1/2) = C ((2:ℝ)^(2*m))⁻¹ * jacPrimitive m := by
  rw [jacI, show jacParam (1/2) = 0 by norm_num [jacParam], sum_eq_single_of_mem m
    (mem_range.mpr (by omega)), jacC_top, map_one, one_mul]
  intro j hj h
  rw [jacC_zero (show j < m by have := mem_range.mp hj; omega), map_zero, zero_mul]

def jacIntegralScale (m : ℕ) : ℝ :=
  ((2:ℝ)^(2*m))⁻¹ * (jacFreq m / (jacFreq m ^ 2 - 4))

theorem jacIntegralScale_pos (hm : 1 ≤ m) : 0 < jacIntegralScale m :=
  mul_pos (by positivity) (div_pos (jacFreq_pos m) (sub_pos.mpr (jacFreq_sq_gt hm)))

theorem jacI_half_neg_one (m : ℕ) :
    eval (-1) (jacI m (1/2)) = jacIntegralScale m * (4 / jacFreq m ^ 2) := by
  rw [jacI_half_poly, eval_C_mul, jacPrimitive_neg_one, jacIntegralScale]
  have hn := (jacFreq_pos m).ne'
  have hd := jacFreq_sq_ne m
  field_simp

theorem jacI_half_neg_one_pos (hm : 1 ≤ m) : 0 < eval (-1) (jacI m (1/2)) := by
  rw [jacI_half_neg_one]
  exact mul_pos (jacIntegralScale_pos hm) (div_pos (by norm_num) (sq_pos_of_pos (jacFreq_pos m)))

theorem jacI_half (m : ℕ) (i : Fin (2*m+1+1)) :
    eval (chebX (2*m+1) i) (jacI m (1/2)) = jacIntegralScale m *
      ((1 - chebX (2*m+1) i ^ 2) * (-1:ℝ)^i.val + 2 / jacFreq m ^ 2 * (1 - (-1:ℝ)^i.val)) := by
  have hT : eval (chebX (2*m+1) i) (jacT m) = (-1:ℝ)^i.val := by
    rw [jacT, show 2*(m:ℤ)+1 = ↑(2*m+1:ℕ) by omega, chebX_T]
  have hU : (chebX (2*m+1) i ^ 2 - 1) * eval (chebX (2*m+1) i) (jacU m) = 0 := by
    by_cases hm : m = 0
    · subst m
      fin_cases i <;> norm_num [chebX, Chebyshev.node]
    have h := chebH_eval (by omega : 2 ≤ 2*m+1) i
    rw [chebH, eval_mul, eval_sub, eval_pow, eval_X, eval_one,
      show ((2*m+1:ℕ):ℤ) - 1 = 2*(m:ℤ) by omega] at h
    exact h
  rw [jacI_half_poly, eval_C_mul, jacIntegralScale]
  simp only [jacPrimitive, eval_mul, eval_C, eval_add, eval_sub, eval_one, eval_pow, eval_X, hT]
  rw [mul_assoc (_ * _), hU, mul_zero, add_zero, mul_assoc]

open Real in
theorem chebX_inner_strict {n : ℕ} (hn : 3 ≤ n)
    {i : Fin (n+1)} (hi : ¬(i = 0 ∨ i = Fin.last n)) :
    4 / (n:ℝ) ^ 2 < 1 - chebX n i ^ 2 := by
  have h0 : 0 < i.val := Nat.pos_of_ne_zero fun he => hi (.inl (Fin.ext he))
  have h1 : i.val < n := Fin.lt_last_iff_ne_last.mpr (not_or.mp hi).2
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hπ := Real.pi_pos
  have h₀ : (1:ℝ) ≤ i.val := by exact_mod_cast h0
  have h₁ : (i.val:ℝ)+1 ≤ n := by exact_mod_cast h1
  have hA : π/n ≤ i.val*π/n :=
    div_le_div_of_nonneg_right (by nlinarith) hn0.le
  have hB : π/n ≤ π - i.val*π/n := by field_simp; nlinarith
  have hC : π/n < π/2 := div_lt_div_of_pos_left hπ (by norm_num) hn'
  have hD : 2/(n:ℝ) < sin (π/n) := by
    rw [show 2/(n:ℝ) = 2/π*(π/n) by field_simp]
    exact Real.mul_lt_sin (by positivity) hC
  have hb : -(π/2) ≤ π/n := (neg_nonpos.mpr (by positivity)).trans (by positivity)
  have hs : 2/(n:ℝ) < sin (i.val*π/n) := by
    refine hD.trans_le ?_
    rcases le_total (i.val*π/n) (π/2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two hb h hA
    rw [← sin_pi_sub (i.val*π/n)]
    exact sin_le_sin_of_le_of_le_pi_div_two hb (by linarith) hB
  have hs' := pow_lt_pow_left₀ hs (by positivity) (by decide : 2 ≠ 0)
  rw [div_pow, Real.sin_sq, show (2:ℝ)^2 = 4 by norm_num] at hs'
  exact hs'

theorem jacI_half_sign (hm : 1 ≤ m) {i : Fin (2*m+1+1)}
    (hi : ¬(i = 0 ∨ i = Fin.last (2*m+1))) (x : ℝ)
    (h₁ : eval (chebX (2*m+1) i) (jacI m (1/2)) - eval (-1) (jacI m (1/2)) ≤ x)
    (h₂ : x ≤ eval (chebX (2*m+1) i) (jacI m (1/2))) :
    0 < (-1:ℝ)^i.val * x := by
  have hs := chebX_inner_strict (by omega : 3 ≤ 2*m+1) hi
  rw [show ((2*m+1:ℕ) : ℝ) = jacFreq m by unfold jacFreq; push_cast; rfl] at hs
  have h := mul_lt_mul_of_pos_left hs (jacIntegralScale_pos hm)
  rw [jacI_half, jacI_half_neg_one] at h₁
  rw [jacI_half] at h₂
  rcases neg_one_pow_eq_or ℝ i.val with he | he
  · rw [he] at h₁ ⊢
    linarith
  rw [he] at h₂ ⊢
  simp only [div_eq_mul_inv] at h h₂
  linarith

end FlatteningBorderRank.RealExample
