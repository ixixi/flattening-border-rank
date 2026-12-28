module

public import FlatteningBorderRank.Algebra.JacobiOperator

/-! # Chebyshev expansion of the Jacobi product

The coefficient recursion annihilates each odd T coefficient of the
residual. Uniqueness in degrees below 2m identifies the product.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

theorem jacC_residual (m : ℕ) (u : ℝ) {i : ℕ} (hi : i ≤ m) :
    jacC m u i * ((jacFreq m ^ 2 - jacFreq i ^ 2)*jacFreq i) =
      ∑ j ∈ Ioc i m, jacC m u j * u * (jacFreq j ^ 2 - jacFreq i ^ 2) := by
  rcases hi.eq_or_lt with rfl | hi
  · simp
  have h := sub_pos.mpr (jacFreq_sq_strict hi)
  rw [show jacC m u i * ((jacFreq m ^ 2 - jacFreq i ^ 2)*jacFreq i) =
      (jacFreq m ^ 2 - jacFreq i ^ 2) * (jacFreq i * jacC m u i) by ring, jacC_rec _ hi,
    mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  unfold jacRatio
  field_simp

theorem jacTriangle_sum (m : ℕ) (f : ℕ → ℕ → ℝ[X]) :
    (∑ i ∈ range (m+1), ∑ j ∈ range i, f i j) =
    ∑ j ∈ range (m+1), ∑ i ∈ Ioc j m, f i j := by
  have h (i : ℕ) (hi : i ∈ range (m+1)) : range i = {j ∈ range (m+1) | j < i} := by
    ext
    simp only [mem_range, mem_filter] at *
    omega
  have h' (j : ℕ) : Ioc j m = {i ∈ range (m+1) | j < i} := by
    ext
    simp only [mem_Ioc, mem_filter, mem_range]
    omega
  trans ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), if j < i then f i j else 0
  · refine sum_congr rfl fun i hi => ?_
    rw [h i hi, sum_filter]
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [h', sum_filter]

theorem jacOp_expansion (m : ℕ) (u : ℝ) :
    jacOp m u (∑ i ∈ range (m+1), C (jacC m u i) * jacU i) = 0 := by
  rw [jacOp_sum]
  simp only [jacOp_C_mul, jacOp_U, mul_sub, sum_sub_distrib, jacU_deriv_sum, mul_sum]
  rw [jacTriangle_sum]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro i hi
  have he := congrArg (fun r => C r * jacT i)
    (jacC_residual m u (Nat.le_of_lt_succ (mem_range.mp hi)))
  simp only [map_sum, sum_mul, map_mul, mul_assoc] at he
  simpa only [map_mul, mul_assoc] using he

theorem jacU_natDegree (i : ℕ) : (jacU i).natDegree = 2*i := by
  unfold jacU
  rw [show 2*(i:ℤ) = ↑(2*i:ℕ) by omega, Chebyshev.natDegree_U_natCast]

theorem jacU_leadingCoeff (i : ℕ) : (jacU i).leadingCoeff = 2^(2*i) := by
  unfold jacU
  rw [show 2*(i:ℤ) = ↑(2*i:ℕ) by omega, Chebyshev.leadingCoeff_U_natCast]

theorem jacF_expand (m : ℕ) (a : ℝ) :
    C ((2:ℝ)^(2*m)) * jacF m a =
      ∑ i ∈ range (m+1), C (jacC m (jacParam a) i) * jacU i := by
  apply sub_eq_zero.mp
  apply jacOp_unique m (jacParam a)
  · rw [jacOp_sub, jacOp_C_mul, jacOp_F, jacOp_expansion, mul_zero, sub_zero]
  intro d hd
  rw [coeff_sub, coeff_C_mul, finsetSum_coeff, sum_range_succ]
  have hs : (∑ i ∈ range m, (C (jacC m (jacParam a) i) * jacU i).coeff d) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [jacU_natDegree]
    have := mem_range.mp hi
    omega
  rw [hs, zero_add, coeff_C_mul, jacC_top, one_mul]
  rcases hd.eq_or_lt with rfl | h
  · have h₁ := (jacF_monic m a).leadingCoeff
    have h₂ := jacU_leadingCoeff m
    rw [leadingCoeff, jacF_natDegree] at h₁
    rw [leadingCoeff, jacU_natDegree] at h₂
    rw [h₁, h₂, mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [jacF_natDegree]; exact h),
      coeff_eq_zero_of_natDegree_lt (by rw [jacU_natDegree]; exact h), mul_zero, sub_self]

theorem jacF_eval (m : ℕ) (a x : ℝ) :
    (2:ℝ)^(2*m) * eval x (jacF m a) =
      ∑ i ∈ range (m+1), jacC m (jacParam a) i * eval x (jacU i) := by
  simpa only [eval_C_mul, eval_finsetSum] using congrArg (eval x) (jacF_expand m a)

theorem jacF_even (m : ℕ) (a x : ℝ) :
    eval (-x) (jacF m a) = eval x (jacF m a) := by
  apply mul_left_cancel₀ (show (2:ℝ)^(2*m) ≠ 0 by positivity)
  rw [jacF_eval, jacF_eval]
  apply sum_congr rfl
  intro i _
  unfold jacU
  rw [show 2*(i:ℤ) = ↑(2*i:ℕ) by omega, Chebyshev.U_eval_neg]
  simp [Int.negOnePow_two_mul]

theorem jacF_one (m : ℕ) (a : ℝ) :
    (2:ℝ)^(2*m) * eval 1 (jacF m a) =
      ∑ i ∈ range (m+1), jacFreq i * jacC m (jacParam a) i := by
  rw [jacF_eval]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, jacU, Chebyshev.U_eval_one, jacFreq]
  push_cast
  rfl

end FlatteningBorderRank.RealExample
