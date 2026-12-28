module

public import FlatteningBorderRank.Algebra.JacobiCoefficients

/-! # A spectral calculation for the Jacobi product equation -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

/-- The residual in the product equation, with u = 1 - 4a². -/
def jacOp (m : ℕ) (u : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (4 * (m:ℝ) * (m+1)) * (X*P + (X^2-1)*derivative P) + C (1-u)*derivative P -
    derivative ((X^2-1)*derivative ((X^2-1)*derivative P))

theorem jacOp_F (m : ℕ) (a : ℝ) : jacOp m (jacParam a) (jacF m a) = 0 := by
  rw [jacOp, jacF_deriv, jacParam, sub_sub_cancel, add_comm, sub_self]

theorem jacOp_sub (m : ℕ) (u : ℝ) (P Q : ℝ[X]) :
    jacOp m u (P-Q) = jacOp m u P - jacOp m u Q := by
  unfold jacOp
  simp only [derivative_sub, mul_sub]
  ring

theorem jacOp_C_mul (m : ℕ) (u a : ℝ) (P : ℝ[X]) :
    jacOp m u (C a * P) = C a * jacOp m u P := by
  unfold jacOp
  simp only [derivative_C_mul, mul_left_comm (X^2-1) (C a)]
  ring

theorem jacOp_sum (m : ℕ) (u : ℝ) (s : Finset ℕ) (P : ℕ → ℝ[X]) :
    jacOp m u (∑ i ∈ s, P i) = ∑ i ∈ s, jacOp m u (P i) := by
  simp only [jacOp, map_sum, mul_sum, mul_add, sum_add_distrib, sum_sub_distrib]

theorem jacPD_coeff (P : ℝ[X]) (d : ℕ) :
    ((X^2-1)*derivative P).coeff (d+1) =
      d * P.coeff d - (d+2 : ℝ)*P.coeff (d+2) := by
  rw [sub_mul, one_mul, coeff_sub, coeff_derivative, sq, mul_assoc, coeff_X_mul]
  cases d with
  | zero => simp; ring
  | succ d =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- Lower-degree solutions are zero, by comparing their highest terms. -/
theorem jacOp_unique (m : ℕ) (u : ℝ) (P : ℝ[X]) (hop : jacOp m u P = 0)
    (hP : ∀ d, 2*m ≤ d → P.coeff d = 0) : P = 0 := by
  by_contra hn
  let d := P.natDegree
  have hc : P.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hd : d < 2*m := lt_of_not_ge (fun h => hc (hP d h))
  have h₁ : P.coeff (d+2) = 0 := coeff_eq_zero_of_natDegree_lt (by change d < _; omega)
  have h₂ : P.coeff (d+2+2) = 0 := coeff_eq_zero_of_natDegree_lt (by change d < _; omega)
  have hh := congrArg (fun Q : ℝ[X] => Q.coeff (d+1)) hop
  simp only [jacOp, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, 
    jacPD_coeff, coeff_derivative, coeff_zero, h₁, h₂] at hh
  push_cast at hh
  have hd' : (d:ℝ) < 2*m := by exact_mod_cast hd
  have h : ((d:ℝ)+1)*(2*m-d)*(2*m+d+2)*P.coeff d = 0 := by
    linear_combination hh
  exact (mul_ne_zero (by have := sub_pos.mpr hd'; positivity) hc) h

theorem jacU_deriv (i : ℕ) :
    X*jacU i + (X^2-1)*derivative (jacU i) = C (jacFreq i) * jacT i := by
  have h := Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) (2*(i:ℤ))
  unfold jacU jacT jacFreq
  push_cast at h
  simp only [map_add, map_mul, map_one, map_ofNat, map_natCast]
  linear_combination -h

theorem jacT_deriv (i : ℕ) : derivative (jacT i) = C (jacFreq i) * jacU i := by
  unfold jacU jacT jacFreq
  rw [Chebyshev.T_derivative_eq_U, add_sub_cancel_right]
  push_cast
  simp [map_ofNat]

theorem jacU_eqn (i : ℕ) :
    derivative ((X^2-1)*derivative ((X^2-1)*derivative (jacU i))) =
      C (jacFreq i ^ 2 - 1)*(X*jacU i+(X^2-1)*derivative (jacU i)) + derivative (jacU i) := by
  have h : (X^2-1)*derivative (jacU i) = C (jacFreq i)*jacT i - X*jacU i := by
    linear_combination jacU_deriv i
  have h' : derivative ((X^2-1)*derivative (jacU i)) =
      C (jacFreq i ^ 2 - 1)*jacU i - X*derivative (jacU i) := by
    rw [h, derivative_sub, derivative_C_mul, jacT_deriv, derivative_mul, derivative_X,
      map_sub, map_pow, map_one]
    ring
  have h'' : (X^2-1)*derivative ((X^2-1)*derivative (jacU i)) =
      C (jacFreq i ^ 2 - 1)*((X^2-1)*jacU i) - X*((X^2-1)*derivative (jacU i)) := by
    rw [h']
    ring
  rw [h'', derivative_sub, derivative_C_mul, derivative_mul, derivative_mul (f := X), h',
    derivative_sub, derivative_one, derivative_X, derivative_X_pow]
  norm_num [map_ofNat]
  ring

theorem jacOp_U (m i : ℕ) (u : ℝ) :
    jacOp m u (jacU i) =
      C ((jacFreq m ^ 2 - jacFreq i ^ 2)*jacFreq i) * jacT i - C u * derivative (jacU i) := by
  have h : 4*(m:ℝ)*(m+1) = jacFreq m ^ 2 - 1 := by unfold jacFreq; ring
  rw [jacOp, jacU_eqn, jacU_deriv, h]
  simp only [map_sub, map_mul, map_one]
  ring

/-- Odd-degree U's are twice the partial sums of odd T's. -/
theorem jacT_partial (i : ℕ) :
    Chebyshev.U ℝ (2*(i:ℤ)-1) = 2*∑ j ∈ range i, jacT j := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := Chebyshev.U_eq_two_mul_T_add_U ℝ (2*(i:ℤ)-1)
    rw [sum_range_succ, mul_add, ← ih, add_comm (Chebyshev.U _ _)]
    unfold jacT
    rw [show 2*((i+1:ℕ):ℤ)-1 = 2*(i:ℤ)-1+2 by omega, h,
      show 2*(i:ℤ)-1+2 = 2*(i:ℤ)+1 by omega]

theorem jacU_deriv_sum (i : ℕ) : derivative (jacU i) =
    ∑ j ∈ range i, C (jacFreq i ^ 2 - jacFreq j ^ 2) * jacT j := by
  induction i with
  | zero => simp [jacU]
  | succ i ih =>
    have h : jacU (i+1) = 2*Chebyshev.T ℝ (2*((i+1:ℕ):ℤ)) + jacU i := by
      unfold jacU
      rw [show 2*((i+1:ℕ):ℤ) = 2*(i:ℤ)+2 by omega, Chebyshev.U_eq_two_mul_T_add_U]
    rw [h, map_add, derivative_mul, derivative_ofNat, zero_mul, zero_add,
      Chebyshev.T_derivative_eq_U, jacT_partial, ih, sum_range_succ (n := i)]
    rw [sum_range_succ (n := i) (f := fun j => C (jacFreq (i+1) ^ 2 - jacFreq j ^ 2) * jacT j)]
    push_cast
    rw [mul_add, mul_add, mul_add, mul_add, add_right_comm]
    congr 1
    · rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      simp only [jacFreq, map_sub, map_pow, map_add, map_one, map_mul, map_natCast, map_ofNat]
      push_cast
      ring
    · simp only [jacFreq, map_sub, map_pow, map_add, map_one, map_mul, map_natCast, map_ofNat]
      push_cast
      ring

end FlatteningBorderRank.RealExample
