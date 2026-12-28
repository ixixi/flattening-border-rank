module

public import FlatteningBorderRank.Algebra.GapChebyshev

/-! # Opposite-parameter Jacobi polynomials

The descending coefficient recursion constructs the monic solutions of
the two Jacobi equations. Their product satisfies a third-order equation.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

/-- Coefficients of the monic polynomial with parameters (-a,a). -/
def jacCoeff (m : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  if j < m then
    -((j : ℝ) + 1) * ((j + 2 : ℝ) * jacCoeff m a (j+2) + 2*a*jacCoeff m a (j+1)) /
      (m * ((m : ℝ) + 1) - j * ((j : ℝ) + 1))
  else if j = m then 1 else 0
termination_by m - j

def jacP (m : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ i ∈ range (m+1), monomial i (jacCoeff m a i)

def jacF (m : ℕ) (a : ℝ) : ℝ[X] := jacP m a * jacP m (-a)

def jacH (m : ℕ) (a : ℝ) : ℝ[X] := (X^2-1) * jacF m a

theorem jacP_coeff (m : ℕ) (a : ℝ) (j : ℕ) : (jacP m a).coeff j = jacCoeff m a j := by
  rw [jacP, finsetSum_coeff, sum_eq_single j]
  · exact coeff_monomial_same j _
  · exact fun i _ hij => coeff_monomial_of_ne _ (Ne.symm hij)
  · intro hj
    have h : m < j := by simp only [mem_range] at hj; omega
    rw [jacCoeff, ite_eq_right (by omega), ite_eq_right h.ne', coeff_monomial_same]

theorem jacP_natDegree (m : ℕ) (a : ℝ) : (jacP m a).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [jacP_coeff, jacCoeff, ite_eq_right (by omega), ite_eq_right hj.ne']
  · rw [jacP_coeff, jacCoeff, ite_eq_right (by omega), ite_eq_left rfl]
    exact one_ne_zero

theorem jacP_monic (m : ℕ) (a : ℝ) : (jacP m a).Monic := by
  rw [Monic, leadingCoeff, jacP_natDegree, jacP_coeff, jacCoeff, ite_eq_right (by omega), ite_eq_left rfl]

theorem jacF_natDegree (m : ℕ) (a : ℝ) : (jacF m a).natDegree = 2*m := by
  rw [jacF, natDegree_mul (jacP_monic _ _).ne_zero (jacP_monic _ _).ne_zero,
      jacP_natDegree, jacP_natDegree, two_mul]

theorem jacF_monic (m : ℕ) (a : ℝ) : (jacF m a).Monic :=
  (jacP_monic _ _).mul (jacP_monic _ _)

theorem jacH_monic (m : ℕ) (a : ℝ) : (jacH m a).Monic := by
  rw [jacH, ← map_one (C (R := ℝ))]
  exact (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).mul (jacF_monic m a)

theorem jacH_natDegree (m : ℕ) (a : ℝ) : (jacH m a).natDegree = 2*m+1+1 := by
  rw [jacH, ← map_one (C (R := ℝ)),
    natDegree_mul (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero (jacF_monic _ _).ne_zero,
    natDegree_X_pow_sub_C, jacF_natDegree]
  omega

theorem jacD_coeff (P : ℝ[X]) (j : ℕ) :
    (derivative ((X^2-1)*derivative P)).coeff j =
      (j+1 : ℝ) * (j * P.coeff j - (j+2 : ℝ)*P.coeff (j+2)) := by
  rw [coeff_derivative, sub_mul, one_mul, coeff_sub, coeff_derivative, sq, mul_assoc,
    coeff_X_mul]
  cases j with
  | zero => simp; ring
  | succ j =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem jacP_deriv (m : ℕ) (a : ℝ) :
    derivative ((X^2-1)*derivative (jacP m a)) =
      C (2*a)*derivative (jacP m a) + C ((m : ℝ)*(m+1))*jacP m a := by
  ext j
  rw [jacD_coeff, coeff_add, coeff_C_mul, coeff_C_mul, coeff_derivative]
  simp only [jacP_coeff]
  by_cases hj : j < m
  · have h : (j:ℝ) < m := by exact_mod_cast hj
    have hd : 0 < (m:ℝ)*(m+1)-j*(j+1:ℝ) := by nlinarith
    rw [jacCoeff.eq_1 m a j, ite_eq_left hj]
    field_simp
    ring
  · have h (k : ℕ) (hk : m < k) : jacCoeff m a k = 0 := by
      rw [jacCoeff, ite_eq_right (by omega), ite_eq_right hk.ne']
    rw [h (j+1) (by omega), h (j+2) (by omega)]
    rcases eq_or_ne j m with rfl | hne
    · ring
    · rw [h j (by omega)]
      ring

/-- The constant of integration for the Wronskian is fixed at 1. -/
theorem jacW (m : ℕ) (a : ℝ) :
    (X^2-1) * (derivative (jacP m a) * jacP m (-a) - jacP m a * derivative (jacP m (-a))) =
      C (2*a) * (jacF m a - C (eval 1 (jacF m a))) := by
  let f := jacP m a
  let g := jacP m (-a)
  let P : ℝ[X] := (X^2-1)*derivative f*g - f*((X^2-1)*derivative g) - C (2*a)*jacF m a
  have h : derivative P = 0 := by
    unfold P f g
    rw [derivative_sub, derivative_sub, derivative_mul, derivative_mul (f := jacP m a),
      jacP_deriv, jacP_deriv, derivative_C_mul, jacF, derivative_mul, mul_neg, map_neg]
    ring
  have h1 : P = C (eval 1 P) := by
    rw [eq_C_of_derivative_eq_zero h, eval_C]
  have he : eval 1 P = -(2*a*eval 1 (jacF m a)) := by
    simp [P]
  rw [he, map_neg, map_mul] at h1
  unfold P f g at h1
  linear_combination h1

/-- Product equation in divergence form. -/
theorem jacF_deriv (m : ℕ) (a : ℝ) :
    derivative ((X^2-1) * derivative ((X^2-1) * derivative (jacF m a))) =
      C (4*a^2) * derivative (jacF m a) +
        C (4 * (m:ℝ) * (m+1)) * (X * jacF m a + (X^2-1) * derivative (jacF m a)) := by
  let p : ℝ[X] := X^2-1
  let f := jacP m a
  let g := jacP m (-a)
  let L := C ((m:ℝ) * (m+1))
  have hf : derivative (p * derivative f) = C (2*a) * derivative f + L*f := jacP_deriv _ _
  have hg : derivative (p * derivative g) = -C (2*a) * derivative g + L*g := by
    unfold p g L
    rw [jacP_deriv, mul_neg, map_neg]
  have hp : derivative p = 2*X := by
    simp [p, derivative_pow, map_ofNat]
  have hR : derivative ((p*derivative f)*(p*derivative g)) = L*p*derivative (jacF m a) := by
    change _ = L*p*derivative (f*g)
    rw [derivative_mul, hf, hg, derivative_mul]
    ring
  have hw : p * (derivative f * g - f * derivative g) =
      C (2*a) * (jacF m a - C (eval 1 (jacF m a))) := jacW _ _
  have h : p * derivative (p * derivative (jacF m a)) =
      C (2*a) * (C (2*a) * (jacF m a - C (eval 1 (jacF m a)))) +
      2*L*(p*jacF m a) + 2*((p*derivative f)*(p*derivative g)) := by
    rw [← hw]
    have hh : p * derivative (jacF m a) = p*derivative f*g + f*(p*derivative g) := by
      change p*derivative (f*g) = _
      rw [derivative_mul]
      ring
    rw [hh, map_add, derivative_mul, derivative_mul (f := f), hf, hg]
    change _ = _ + 2*L*(p*(f*g)) + _
    ring
  have hl : derivative (2*L) = 0 := by simp [L, derivative_mul]
  change derivative (p * derivative (p * derivative (jacF m a))) =
    _ + _ * (_ + p * _)
  rw [h, map_add, map_add, derivative_C_mul, derivative_C_mul, derivative_sub,
    derivative_C, derivative_mul (f := 2*L), hl, derivative_mul (f := p), hp, derivative_mul (f := 2), hR]
  simp only [L, map_mul, map_pow, map_ofNat, derivative_ofNat]
  ring

end FlatteningBorderRank.RealExample
