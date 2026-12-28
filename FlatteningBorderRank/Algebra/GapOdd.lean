module

public import FlatteningBorderRank.Algebra.GapChebyshev

/-! # Optimality for odd numbers of summands

The correction in the multipliers vanishes at both endpoints precisely
when n is even. A single interpolation polynomial handles the interior
and the endpoints in the slope computation.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial Polynomial.Chebyshev Real

variable {n : ℕ}

def chebMu (n : ℕ) (i : Fin (n+1)) : ℝ :=
  1 - chebX n i ^ 2 - 2 / (n:ℝ) ^ 2 * (1 - (-1) ^ i.val)

theorem chebMu_endpoint (hn : 2 ≤ n) (he : Even n) (i : Fin (n+1))
    (hi : i = 0 ∨ i = Fin.last n) : chebMu n i = 0 := by
  rw [chebMu, chebX_endpoint hn i hi]
  rcases hi with rfl | rfl <;> simp [he.neg_one_pow]

theorem chebMu_nonneg (hn : 2 ≤ n) (he : Even n) (i : Fin (n+1)) : 0 ≤ chebMu n i := by
  by_cases hi : i = 0 ∨ i = Fin.last n
  · rw [chebMu_endpoint hn he i hi]
  have h := pow_le_pow_left₀ (by positivity) (chebX_inner hn hi) 2
  rw [Real.sin_sq, div_pow] at h
  rw [chebMu, chebX, Chebyshev.node]
  rcases neg_one_pow_eq_or ℝ i.val with hs | hs
  · rw [hs, sub_self, mul_zero, sub_zero]
    exact le_trans (by positivity) h
  · rw [hs]
    convert sub_nonneg.mpr h using 1
    ring

/-- A degree-n representation of the certificate polynomial. -/
def chebB (n : ℕ) : ℝ[X] :=
  Polynomial.C (n:ℝ) * ((X ^ 2 - 1) * U ℝ (n-2)) +
    Polynomial.C (2 / (n:ℝ)) * (1 - Chebyshev.T ℝ n)

theorem chebB_degree (hn : 2 ≤ n) : (chebB n).natDegree < n+1 := by
  apply Nat.lt_succ_of_le
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [show (n:ℤ) - 2 = ↑(n-2 : ℕ) by omega, natDegree_U_natCast,
      ← map_one (Polynomial.C (R := ℝ)), natDegree_X_pow_sub_C]
    omega
  · apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    simp [natDegree_T]

theorem chebB_eq (n : ℕ) :
    chebB n = Polynomial.C (n:ℝ) *
      ((1-X^2) * Chebyshev.T ℝ n + X * chebH n) +
      Polynomial.C (2 / (n:ℝ)) * (1 - Chebyshev.T ℝ n) := by
  have h := T_eq_X_mul_U_sub_U ℝ ((n:ℤ)-2)
  rw [sub_add_cancel, show (n:ℤ)-2+1 = n-1 by omega] at h
  rw [chebB, chebH, h]
  ring

theorem chebB_eval (hn : 2 ≤ n) (he : Even n) (i : Fin (n+1)) :
    eval (chebX n i) (chebB n) =
      chebMu n i * eval (chebX n i) (derivative (chebH n)) := by
  rw [chebB_eq]
  simp only [eval_add, eval_C, eval_mul, eval_sub, eval_one, eval_pow, eval_X, chebX_T,
    chebH_eval hn, mul_zero, add_zero]
  by_cases hi : i = 0 ∨ i = Fin.last n
  · rw [chebMu_endpoint hn he i hi, chebX_endpoint hn i hi]
    rcases hi with rfl | rfl <;> simp [he.neg_one_pow]
  · rw [chebH_deriv_inner hn hi, chebMu]
    have hh : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rcases neg_one_pow_eq_or ℝ i.val with hs | hs <;> rw [hs] <;> field_simp <;> ring

theorem chebB_deriv (hn : 2 ≤ n) (i : Fin (n+1)) :
    eval (chebX n i) (derivative (chebB n)) =
      ((n:ℝ)-2) * chebX n i * eval (chebX n i) (derivative (chebH n)) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hU := chebH_eval hn i
  rw [chebH, eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hU
  rw [chebB_eq]
  simp only [map_add, derivative_C, derivative_mul, derivative_sub, derivative_X_pow,
    derivative_one, derivative_X, T_derivative_eq_U, eval_add, eval_sub, eval_C,
    eval_mul, eval_pow, eval_X, eval_one, eval_zero, eval_intCast, chebH_eval hn, chebH_deriv]
  norm_num
  field_simp
  linear_combination (2 - (n:ℝ)^2) * hU

theorem chebX_slope (hn : 2 ≤ n) (he : Even n) (i : Fin (n+1)) :
    nodeSlope (chebX n) (chebMu n) i = ((n:ℝ)-2) * chebX n i := by
  let q := (2:ℝ) ^ (n-1)
  have hq : q ≠ 0 := by unfold q; positivity
  have hd (j : Fin (n+1)) :
      eval (chebX n j) (derivative (chebH n)) = q * nodeDen (chebX n) j := by
    rw [chebH_nodal hn, derivative_C_mul, eval_C_mul, nodeDen_deriv]
  let B := Polynomial.C q⁻¹ * chebB n
  have hb : B.natDegree < n+1 := (natDegree_C_mul_le _ _).trans_lt (chebB_degree hn)
  have hv (j : Fin (n+1)) : B.eval (chebX n j) = chebMu n j * nodeDen (chebX n) j := by
    rw [show B = Polynomial.C q⁻¹ * chebB n from rfl, eval_C_mul, chebB_eval hn he, hd]
    field_simp
  have hs := nodeSlope_poly (chebX_anti n).injective hb hv i
  apply mul_left_cancel₀ (nodeDen_ne_zero (chebX_anti n).injective i)
  rw [← hs, show B = Polynomial.C q⁻¹ * chebB n from rfl, derivative_C_mul, eval_C_mul,
    chebB_deriv hn, hd]
  field_simp

theorem chebNodes_sq (hn : 2 ≤ n) :
    (∑ j, chebNodes n j ^ 2) =
      ((n:ℝ)+2) / 2 * ((2:ℝ) ^ (n-1) / n) ^ ((2:ℝ)/n) := by
  simp only [chebNodes, mul_pow, ← mul_sum, chebX_sq hn, chebScale]
  rw [← Real.rpow_mul_natCast (by positivity), mul_comm, div_eq_mul_inv (2:ℝ) n]
  push_cast
  rw [mul_comm (n:ℝ)⁻¹]

/-- The optimizer is a scaled grid of Chebyshev extrema for odd cardinality. -/
theorem optNodes_odd (hn : 2 ≤ n) (he : Even n) : optNodes (n+1) = chebNodes n := by
  symm
  rcases hn.eq_or_lt with h | h
  · subst n
    apply optNodes_unique (by decide) (chebNodes_mem hn)
    rw [chebNodes_sq hn, V_three]
    norm_num
  have hc : (0:ℝ) < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast h)
  have ha := chebScale_pos hn
  apply nodeSlope_optimal (by omega) (chebNodes_mem hn)
    (div_pos hc (sq_pos_of_pos ha)) (chebMu_nonneg hn he) _ _
  · intro i
    by_cases hi : i = 0 ∨ i = Fin.last n
    · rw [chebMu_endpoint hn he i hi, zero_mul]
    · rw [chebNodes_abs_den hn, ite_eq_right hi, Real.log_one, mul_zero]
  · exact nodeSlope_scale _ ha (chebX_slope hn he)

theorem V_odd (hn : 2 ≤ n) (he : Even n) :
    V (n+1) = ((n:ℝ)+2) / 2 * ((2:ℝ) ^ (n-1) / n) ^ ((2:ℝ)/n) := by
  rw [V, optNodes_odd hn he]
  exact chebNodes_sq hn

/-- Normalized limiting absolute coefficients for odd cardinality. -/
theorem optNodes_weight_odd (hn : 2 ≤ n) (he : Even n) (i : Fin (n+1)) :
    |nodeDen (optNodes (n+1)) i|⁻¹ = if i = 0 ∨ i = Fin.last n then 1/2 else 1 := by
  rw [optNodes_odd hn he, chebNodes_abs_den hn]
  split <;> norm_num

end FlatteningBorderRank.RealExample
