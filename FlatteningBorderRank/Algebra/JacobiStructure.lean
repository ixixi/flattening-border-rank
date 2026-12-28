module

public import FlatteningBorderRank.Algebra.JacobiExpansion

/-! # Normalization, reflection and parameter dependence -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

/-- The differential equation characterizes the monic Jacobi polynomial. -/
theorem jacP_unique (m : ℕ) (a : ℝ) (P : ℝ[X]) (hp : P.Monic) (hd : P.natDegree = m)
    (he : derivative ((X^2-1)*derivative P) =
      C (2*a)*derivative P + C ((m : ℝ)*(m+1))*P) : P = jacP m a := by
  let Q := P - jacP m a
  have hQ : derivative ((X^2-1)*derivative Q) =
      C (2*a)*derivative Q + C ((m : ℝ)*(m+1))*Q := by
    unfold Q
    rw [derivative_sub, mul_sub, derivative_sub, he, jacP_deriv]
    ring
  apply sub_eq_zero.mp
  change Q = 0
  by_contra hn
  let j := Q.natDegree
  have hq : Q.coeff j ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hj : j < m := by
    by_contra! h
    apply hq
    rw [show Q = P - jacP m a from rfl, coeff_sub]
    rcases h.eq_or_lt with heq | h
    · have h₁ := hp.leadingCoeff
      have h₂ := (jacP_monic m a).leadingCoeff
      rw [leadingCoeff, hd] at h₁
      rw [leadingCoeff, jacP_natDegree] at h₂
      rw [← heq, h₁, h₂, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact h),
        coeff_eq_zero_of_natDegree_lt (by rw [jacP_natDegree]; exact h), sub_self]
  have h := congrArg (fun R : ℝ[X] => R.coeff j) hQ
  have h₁ : Q.coeff (j+1) = 0 := coeff_eq_zero_of_natDegree_lt (by change j < _; omega)
  have h₂ : Q.coeff (j+2) = 0 := coeff_eq_zero_of_natDegree_lt (by change j < _; omega)
  simp only [jacPD_coeff, coeff_add, coeff_C_mul, coeff_derivative, h₁, h₂] at h
  have hzero : ((m : ℝ) - j) * (m+j+1 : ℝ) * Q.coeff j = 0 := by linear_combination -h
  have hpos : 0 < (m:ℝ) - j := sub_pos.mpr (by exact_mod_cast hj)
  exact (mul_ne_zero (by positivity) hq) hzero

theorem jacP_reflect (m : ℕ) (a : ℝ) :
    jacP m (-a) = C ((-1:ℝ)^m) * (jacP m a).comp (-X) := by
  symm
  apply jacP_unique
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by simp), leadingCoeff_neg,
      leadingCoeff_X, jacP_natDegree, (jacP_monic _ _).leadingCoeff, one_mul, ← mul_pow]
    simp
  · rw [natDegree_C_mul (by simp), natDegree_comp, jacP_natDegree, natDegree_neg,
      natDegree_X, mul_one]
  · let f := jacP m a
    have h : (X^2-1)*derivative (f.comp (-X)) = -((X^2-1)*derivative f).comp (-X) := by
      rw [derivative_comp, derivative_neg, derivative_X, mul_comp, sub_comp, one_comp, pow_comp,
        X_comp, neg_sq]
      ring
    rw [derivative_C_mul, mul_left_comm (X^2-1) (C _), h, derivative_C_mul,
      derivative_neg, derivative_comp, derivative_neg, derivative_X]
    unfold f
    rw [jacP_deriv, add_comp, mul_comp, mul_comp, C_comp, C_comp, derivative_comp,
      derivative_neg, derivative_X, mul_neg 2 a, map_neg]
    ring

theorem jacCoeff_poly (m j : ℕ) :
    ∃ P : ℝ[X], ∀ a : ℝ, jacCoeff m a j = eval a P := by
  induction j using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨m, fun j hj => ⟨0, fun a => ?_⟩⟩
    rw [jacCoeff, ite_eq_right (by omega), ite_eq_right hj.ne', eval_zero]
  | step j ih =>
    by_cases hj : j < m
    · obtain ⟨P, hp⟩ := ih (j+2) (by omega)
      obtain ⟨Q, hq⟩ := ih (j+1) (by omega)
      refine ⟨C (-(j+1 : ℝ)) * (C (j+2:ℝ)*P + C 2*X*Q) *
        C ((m:ℝ)*(m+1)-j*(j+1:ℝ))⁻¹, fun a => ?_⟩
      rw [jacCoeff, ite_eq_left hj, hp, hq]
      simp only [eval_C, eval_X, eval_mul, eval_add, div_eq_mul_inv]
    · refine ⟨C (if j = m then 1 else 0), fun a => ?_⟩
      rw [jacCoeff, ite_eq_right hj, eval_C]

/-- Each Chebyshev coefficient is a polynomial in u with nonnegative coefficients. -/
theorem jacC_poly (m i : ℕ) :
    ∃ P : ℝ[X], (∀ u : ℝ, jacC m u i = eval u P) ∧ ∀ k, 0 ≤ P.coeff k := by
  induction i using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨m, fun i hi => ⟨0, fun u => ?_, fun k => by simp⟩⟩
    rw [jacC, ite_eq_right (by omega), ite_eq_right hi.ne', eval_zero]
  | step i ih =>
    by_cases hi : i < m
    · let P : ℕ → ℝ[X] := fun j => if h : i < j then (ih j h).choose else 0
      have hp (j : ℕ) (hj : i < j) : (∀ u : ℝ, jacC m u j = eval u (P j)) ∧
          ∀ k, 0 ≤ (P j).coeff k := by
        simpa [P, hj] using (ih j hj).choose_spec
      refine ⟨X * (C (jacFreq i)⁻¹ * ∑ j ∈ Ioc i m, C (jacRatio m i j) * P j), ?_, ?_⟩
      · intro u
        apply mul_left_cancel₀ (jacFreq_pos i).ne'
        rw [jacC_rec _ hi, eval_mul, eval_X, eval_C_mul, eval_finsetSum, mul_left_comm,
          mul_inv_cancel_left₀ (jacFreq_pos i).ne']
        congr 1
        exact sum_congr rfl fun j hj => by rw [(hp _ (mem_Ioc.mp hj).1).1, eval_C_mul]
      · intro k
        cases k with
        | zero => simp
        | succ k =>
          rw [coeff_X_mul, coeff_C_mul, finsetSum_coeff]
          apply mul_nonneg (inv_nonneg.mpr (jacFreq_pos i).le)
          apply sum_nonneg
          intro j hj
          obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hj
          rw [coeff_C_mul]
          exact mul_nonneg (jacRatio_pos h₁ h₂).le ((hp j h₁).2 k)
    · by_cases he : i = m
      · subst i
        refine ⟨1, fun u => by simp [jacC_top], fun k => ?_⟩
        rw [coeff_one]
        split <;> norm_num
      · refine ⟨0, fun u => ?_, fun k => by simp⟩
        rw [jacC, ite_eq_right hi, ite_eq_right he, eval_zero]

theorem jacF_half (m : ℕ) :
    C ((2:ℝ)^(2*m)) * jacF m (1/2) = jacU m := by
  rw [jacF_expand, show jacParam (1/2) = 0 by norm_num [jacParam], sum_range_succ]
  have h : (∑ i ∈ range m, C (jacC m 0 i) * jacU i) = 0 :=
    sum_eq_zero fun _ hi => by rw [jacC_zero (mem_range.mp hi), map_zero, zero_mul]
  rw [h, zero_add, jacC_top, map_one, one_mul]

theorem jacC_pos {m i : ℕ} {u : ℝ} (hu : 0 < u) (hi : i ≤ m) : 0 < jacC m u i := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [jacC_top]
    exact one_pos
  · simpa only [jacC_zero hi] using jacC_lt (le_refl 0) hu hi

theorem jacC_next (m : ℕ) (u : ℝ) :
    jacC (m+1) u m = u / jacFreq m := by
  apply mul_left_cancel₀ (jacFreq_pos m).ne'
  rw [jacC_rec _ (Nat.lt_succ_self m), sum_Ioc_succ_top le_rfl, Ioc_self,
    sum_empty, zero_add, jacRatio_top (Nat.lt_succ_self m), jacC_top, mul_one, mul_one,
    mul_div_cancel₀ _ (jacFreq_pos m).ne']

end FlatteningBorderRank.RealExample
