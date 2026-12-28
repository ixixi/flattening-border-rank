module

public import FlatteningBorderRank.Algebra.CapSmall
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.MeanInequalities

/-! # Comparing the product of cosines with the cosine at a common angle -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Real

variable {d : ℕ}

theorem capCos_mean (hd : 0 < d) (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ π / 2) :
    ∏ i, cos (x i) ≤ cos ((∑ i, x i) / d) ^ d := by
  have h₀ (i) : 0 ≤ cos (x i) := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [(abs_le.mp (hx i)).1]) (abs_le.mp (hx i)).2
  have hs : 0 < ∑ _i : Fin d, (1 : ℝ) := by simpa
  have ha := geom_mean_le_arith_mean univ (fun _ => 1) (fun i => cos (x i))
    (fun _ _ => zero_le_one) hs (fun i _ => h₀ i)
  have hj := strictConcaveOn_cos_Icc.concaveOn.le_map_centerMass (p := x)
    (fun _ _ => zero_le_one) hs (fun i _ => abs_le.mp (hx i))
  simp only [centerMass, Function.comp_apply, one_mul, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, mul_one, smul_eq_mul, ← div_eq_inv_mul] at hj
  simp only [rpow_one, one_mul, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one] at ha
  have hn := prod_nonneg (s := univ) (fun i _ => h₀ i)
  simpa only [rpow_inv_natCast_pow hn hd.ne'] using
    pow_le_pow_left₀ (rpow_nonneg hn _) (ha.trans hj) d

theorem capCos_arg (z : Circle) : cos (z : ℂ).arg = (z : ℂ).re := by
  rw [Complex.cos_arg z.coe_ne_zero, Circle.norm_coe, div_one]

theorem capCos_branch (hd : 2 ≤ d) (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ π / 2)
    (s : ℝ) (hs : 0 ≤ s) (he : cos s = cos (∑ i, x i)) (hp : s ≤ π) :
    ∏ i, cos (x i) ≤ cos (s / d) ^ d := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : s ≤ |∑ i, x i| := by
    by_contra! h
    have hl := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hp h
    rw [cos_abs, ← he] at hl
    exact lt_irrefl _ hl
  have hn : |∑ i, x i| / (d:ℝ) ≤ π / 2 := by
    rw [div_le_iff₀ hd', mul_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ => hx i)
  refine (capCos_mean (by omega) x hx).trans ?_
  rw [← cos_abs ((∑ i, x i) / d), abs_div, abs_of_pos hd']
  apply pow_le_pow_left₀
  · exact cos_nonneg_of_neg_pi_div_two_le_of_le
      (le_trans (by linarith [pi_pos] : -(π/2) ≤ 0) (by positivity)) hn
  · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (div_le_div_of_nonneg_right hm hd'.le)

theorem capCos_bound (hd : 2 ≤ d) (z : Fin d → Circle) :
    ∃ θ : ℝ, 0 ≤ θ ∧ d*θ ≤ π ∧ cos (d*θ) = (∏ i, (z i : ℂ)).re ∧
      ∏ i, (z i : ℂ).re ≤ cos θ ^ d := by
  let p := ∏ i, z i
  let s := |(p : ℂ).arg|
  have hs : 0 ≤ s := abs_nonneg _
  have hp : s ≤ π := Complex.abs_arg_le_pi _
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : cos s = (∏ i, (z i : ℂ)).re := by
    rw [show s = _ from rfl, cos_abs, capCos_arg]
    exact congrArg Complex.re (map_prod Circle.coeHom z univ)
  refine ⟨s / d, by positivity, ?_, ?_, ?_⟩
  · rwa [mul_div_cancel₀ _ hd'.ne']
  · rwa [mul_div_cancel₀ _ hd'.ne']
  by_cases hn : 0 < ∏ i, (z i : ℂ).re
  · let y := fun i => if 0 ≤ (z i : ℂ).re then z i else -z i
    have hy (i) : (y i : ℂ).re = |(z i : ℂ).re| := by
      dsimp [y]
      split_ifs with hi
      · exact (abs_of_nonneg hi).symm
      · rw [Circle.coe_neg, Complex.neg_re, abs_of_neg (not_le.mp hi)]
    have hprod : (∏ i, (y i : ℂ)) = ∏ i, (z i : ℂ) := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne')
      conv => rhs; arg 1; rw [← abs_of_pos hn, abs_prod]
      rw [Complex.ofReal_prod, Complex.ofReal_prod, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      dsimp [y]
      split_ifs with hi
      · rw [abs_of_nonneg hi]
      · rw [Circle.coe_neg, abs_of_neg (not_le.mp hi), Complex.ofReal_neg, mul_neg, neg_mul]
    let x := fun i => (y i : ℂ).arg
    have hx (i) : |x i| ≤ π / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [hy]; exact abs_nonneg _)
    have hsum (S : Finset (Fin d)) : Circle.exp (∑ i ∈ S, x i) = ∏ i ∈ S, y i := by
      induction S using Finset.induction_on with
      | empty => simp [Circle.exp_zero]
      | @insert i S hi ih =>
        rw [sum_insert hi, prod_insert hi, Circle.exp_add, ih, show Circle.exp (x i) = _
          from Circle.exp_arg (y i)]
    have ht : cos s = cos (∑ i, x i) := by
      rw [← Complex.exp_ofReal_mul_I_re (∑ i, x i), ← Circle.coe_exp, hsum, he, ← hprod]
      exact congrArg Complex.re (map_prod Circle.coeHom y univ).symm
    have h := capCos_branch hd x hx s hs ht hp
    simpa only [x, capCos_arg, hy, ← abs_prod, abs_of_pos hn] using h
  · refine (not_lt.mp hn).trans (pow_nonneg ?_ _)
    apply cos_nonneg_of_neg_pi_div_two_le_of_le
    · exact le_trans (by linarith [pi_pos] : -(π/2) ≤ 0) (by positivity)
    · rw [div_le_iff₀ hd']
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith [pi_pos]

theorem capCos_signed (hd : 2 ≤ d) (z : Fin d → Circle) (a b : ℝ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ d*θ ≤ π ∧
      a*b*(∏ i, (z i : ℂ)).re = -(|a| * |b|) *cos (d*θ) ∧
      -(|a| * |b|) *cos θ ^ d ≤ a*b*∏ i, (z i : ℂ).re := by
  cases d with
  | zero => omega
  | succ d =>
    by_cases h : a*b ≤ 0
    · obtain ⟨θ,h₀,h₁,h₂,h₃⟩ := capCos_bound hd z
      refine ⟨θ,h₀,h₁,?_,?_⟩
      · rw [← abs_mul, abs_of_nonpos h, neg_neg, h₂]
      · rw [← abs_mul, abs_of_nonpos h, neg_neg]
        exact mul_le_mul_of_nonpos_left h₃ h
    · let y := fun i => if i = (0 : Fin (d+1)) then -z i else z i
      obtain ⟨θ,h₀,h₁,h₂,h₃⟩ := capCos_bound hd y
      have hy : (∏ i, (y i : ℂ)) = -(∏ i, (z i : ℂ)) := by
        simp [y, Fin.prod_univ_succ, Circle.coe_neg]
      have hy' : (∏ i, (y i : ℂ).re) = -(∏ i, (z i : ℂ).re) := by
        simp [y, Fin.prod_univ_succ, Circle.coe_neg]
      rw [hy, Complex.neg_re] at h₂
      rw [hy'] at h₃
      refine ⟨θ,h₀,h₁,?_,?_⟩
      · rw [← abs_mul, abs_of_pos (not_le.mp h), h₂, neg_mul_neg]
      · rw [← abs_mul, abs_of_pos (not_le.mp h), neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le.mp h₃) (not_le.mp h).le

end FlatteningBorderRank.RealExample
end
end
