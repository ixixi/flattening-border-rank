module

public import FlatteningBorderRank.Algebra.GapBalance
public import FlatteningBorderRank.Algebra.JacobiOperator

/-! # Nodal derivatives and the second moment of the Jacobi roots -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

variable {m : ℕ} {a : ℝ} {x : Fin (2*m+1+1) → ℝ}

/-- Read the coefficient of X^(2m−1) in the product differential equation. -/
theorem jacF_subcoeff (hm : 1 ≤ m) (a : ℝ) :
    (jacF m a).coeff (2*m-2) =
      ((1-4*a^2)/(2*(m:ℝ)-1) - (2*(m:ℝ)-1))/4 := by
  have ht := (jacF_monic m a).coeff_natDegree
  rw [jacF_natDegree] at ht
  have hz : (jacF m a).coeff (2*m+2) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [jacF_natDegree]; omega)
  have h := congrArg (fun P : ℝ[X] => P.coeff (2*m-2+1)) (jacF_deriv m a)
  rw [jacD_coeff, coeff_add, coeff_C_mul, coeff_C_mul, coeff_add, coeff_X_mul,
    coeff_derivative, show 2*m-2+1+1 = 2*m by omega, show 2*m-2+1+2 = 2*m+1 by omega,
    jacPD_coeff, jacPD_coeff, show 2*m-2+2 = 2*m by omega, ht, hz] at h
  push_cast [Nat.cast_sub (show 2 ≤ 2*m by omega)] at h
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 2*(m:ℝ)-1 ≠ 0 := by linarith
  have hm' : 2*(m:ℝ) ≠ 0 := by linarith
  field_simp
  apply mul_left_cancel₀ hm'
  linear_combination -h

theorem jacH_moment (hm : 1 ≤ m) (hx : ∑ i, x i = 0)
    (hh : jacH m a = Lagrange.nodal univ x) :
    ∑ i, x i ^ 2 = (jacFreq m + 2)/2 - (1-4*a^2)/(2*(jacFreq m-2)) := by
  have ht := (jacF_monic m a).coeff_natDegree
  rw [jacF_natDegree] at ht
  rw [nodal_coeff_second (by omega) hx, ← hh, Nat.add_sub_cancel, jacH,
    sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', ite_eq_left (by omega), ht,
    jacF_subcoeff hm, jacFreq, show 2*(m:ℝ)+1-2 = 2*(m:ℝ)-1 by ring]
  rw [div_mul_eq_div_div_swap]
  ring

/-- At an interior root, the derivative agrees up to sign with the
Wronskian times X²−1. -/
theorem jacH_inner {t : ℝ} (ha : 0 < a) (hf : 0 < (jacF m a).eval 1)
    (ht : t ≠ 1) (ht' : t ≠ -1) (hz : (jacH m a).eval t = 0) :
    |(derivative (jacH m a)).eval t| = 2*a*(jacF m a).eval 1 := by
  have hne : t^2-1 ≠ 0 := sub_ne_zero.mpr fun he => (sq_eq_one_iff.mp he).elim ht ht'
  rw [jacH, eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hz
  have hF := (mul_eq_zero.mp hz).resolve_left hne
  have hw := congrArg (eval t) (jacW m a)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, hF, zero_sub] at hw
  rw [jacH, derivative_mul, eval_add, eval_mul, hF, mul_zero, zero_add,
    eval_mul, eval_sub, eval_pow, eval_X, eval_one, jacF, derivative_mul, eval_add,
    eval_mul, eval_mul]
  rw [jacF, eval_mul] at hF
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) ha) hf
  rcases mul_eq_zero.mp hF with h | h
  · rw [h, zero_mul, add_zero]
    rw [h, zero_mul, sub_zero, mul_neg] at hw
    rw [hw, abs_neg, abs_of_pos hp]
    rfl
  · rw [h, mul_zero, zero_add]
    rw [h, mul_zero, zero_sub, mul_neg, mul_neg, neg_inj] at hw
    rw [hw, abs_of_pos hp]
    rfl

theorem jacH_endpoint (he : (jacF m a).eval (-1) = (jacF m a).eval 1)
    (hf : 0 < (jacF m a).eval 1) {t : ℝ} (ht : t = 1 ∨ t = -1) :
    |(derivative (jacH m a)).eval t| = 2*(jacF m a).eval 1 := by
  have hp : 0 < 2*(jacF m a).eval 1 := by positivity
  rcases ht with rfl | rfl <;>
    norm_num [jacH, derivative_mul, derivative_sub, derivative_X_pow, he, abs_of_pos hf]

/-- Dilation sending all interior derivatives to absolute value one. -/
def jacScale (m : ℕ) : ℝ :=
  ((2 * jacA m * (jacF m (jacA m)).eval 1)⁻¹) ^ (jacFreq m)⁻¹

theorem jacScale_pos (ha : 0 < jacA m) (hf : 0 < (jacF m (jacA m)).eval 1) :
    0 < jacScale m := by
  unfold jacScale
  positivity

theorem jacScale_pow (ha : 0 < jacA m) (hf : 0 < (jacF m (jacA m)).eval 1) :
    jacScale m ^ (2*m+1) = (2 * jacA m * (jacF m (jacA m)).eval 1)⁻¹ := by
  have hn : ((2*m+1:ℕ) : ℝ) = jacFreq m := by unfold jacFreq; push_cast; rfl
  rw [jacScale, ← hn, Real.rpow_inv_natCast_pow (by positivity) (by omega)]

theorem jacNodes_abs_den (ha : 0 < jacA m) (hf : 0 < (jacF m (jacA m)).eval 1)
    (he : (jacF m (jacA m)).eval (-1) = (jacF m (jacA m)).eval 1)
    (hx : StrictAnti x) (h0 : x 0 = 1) (hn : x (Fin.last (2*m+1)) = -1)
    (hh : jacH m (jacA m) = Lagrange.nodal univ x) (i : Fin (2*m+1+1)) :
    |nodeDen (fun j => jacScale m * x j) i| =
      if i = 0 ∨ i = Fin.last (2*m+1) then (jacA m)⁻¹ else 1 := by
  rw [nodeDen_scale, Nat.add_sub_cancel, jacScale_pow ha hf, abs_mul,
    abs_of_pos (by positivity : 0 < (2 * jacA m * (jacF m (jacA m)).eval 1)⁻¹),
    ← nodeDen_deriv, ← hh]
  split
  · next hi =>
      rw [jacH_endpoint he hf (hi.imp (fun h => h ▸ h0) (fun h => h ▸ hn))]
      field_simp
  · next hi =>
      have h1 : x i ≠ 1 := h0 ▸ hx.injective.ne (not_or.mp hi).1
      have h2 : x i ≠ -1 := hn ▸ hx.injective.ne (not_or.mp hi).2
      rw [jacH_inner ha hf h1 h2 (by rw [hh, Lagrange.eval_nodal_at_node (mem_univ i)])]
      field_simp

end FlatteningBorderRank.RealExample
