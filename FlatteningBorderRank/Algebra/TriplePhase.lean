module

public import FlatteningBorderRank.Algebra.TripleSlot

/-! # Bounding the total phase error by the loss of correlation -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

variable {d : ℕ}

def tripleSlope (x y : Circle) : ℝ := across x y / along x y

theorem triplePhase_one (x y : Circle) :
    ‖(y : ℂ) - ↑(along x y) * ↑x * (Circle.exp (tripleSlope x y) : ℂ)‖ ≤
      8*(1 - |along x y|) := by
  let a := along x y
  let b := across x y
  let t := b/a
  have h : a^2 + b^2 = 1 := along_across_sq _ _
  change ‖(y : ℂ) - ↑a * ↑x * (Circle.exp t : ℂ)‖ ≤ 8*(1 - |a|)
  by_cases ha : |a| < 3/4
  · apply (norm_sub_le _ _).trans
    simp only [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, mul_one]
    linarith
  have hp : 0 < |a| := by linarith
  have hb : |b| ≤ |a| := by nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
  have ht : ‖(t : ℂ) * Complex.I‖ ≤ 1 := by
    simp [t, div_le_iff₀ hp, hb]
  have hy : (y : ℂ) = ↑a * ↑x + ↑b * ↑x * Complex.I := by
    have hu := dir_unit x
    simp only [dir, ↓reduceIte, one_ne_zero] at hu
    apply Complex.ext <;>
      simp [a, b, along, across, dir, Complex.mul_re, Complex.mul_im]
    · linear_combination -(y : ℂ).re * hu
    · linear_combination -(y : ℂ).im * hu
  have he : ↑a * ↑x * (Circle.exp t : ℂ) - (y : ℂ) =
      ↑a * ↑x * (Complex.exp (↑t*Complex.I) - 1 - ↑t*Complex.I) := by
    have hat : a * t = b := mul_div_cancel₀ b (abs_pos.mp hp)
    rw [Circle.coe_exp, hy]
    have hat' := congrArg Complex.ofReal hat
    rw [Complex.ofReal_mul] at hat'
    linear_combination (x : ℂ) * Complex.I * hat'
  rw [norm_sub_rev, he, norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le ht) hp.le).trans
  simp only [t, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_div, div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hp)]
  rw [sq_abs b]
  have h₁ : |a| ≤ 1 := by nlinarith [sq_abs a, sq_nonneg b]
  have h₂ : 1 - |a|^2 ≤ 8*(1-|a|)*|a| := by nlinarith
  rw [sq_abs a] at h₂
  nlinarith only [mul_le_mul_of_nonneg_left h₂ hp.le, congrArg (|a| * ·) h]

theorem triplePhase (x y : Fin d → Circle) (S : Finset (Fin d)) :
    ‖(∏ i ∈ S, (y i : ℂ)) - ↑(tripleDot x y S) * (∏ i ∈ S, (x i : ℂ)) *
      (Circle.exp (∑ i ∈ S, tripleSlope (x i) (y i)) : ℂ)‖ ≤
      8*(1 - |tripleDot x y S|) := by
  induction S using Finset.induction_on with
  | empty => simp [tripleDot]
  | @insert i S hi ih =>
    have h : tripleDot x y (insert i S) = along (x i) (y i) * tripleDot x y S := prod_insert hi
    rw [prod_insert hi, prod_insert hi, sum_insert hi, h, Circle.exp_add,
      Circle.coe_mul, Complex.ofReal_mul, abs_mul]
    let a := along (x i) (y i)
    let A := (a : ℂ) * (x i : ℂ) * (Circle.exp (tripleSlope (x i) (y i)) : ℂ)
    let Y := ∏ i ∈ S, (y i : ℂ)
    let X := ↑(tripleDot x y S) * (∏ i ∈ S, (x i : ℂ)) *
      (Circle.exp (∑ i ∈ S, tripleSlope (x i) (y i)) : ℂ)
    have e : ‖(y i : ℂ) * Y - A * X‖ ≤ 8*(1 - |a| * |tripleDot x y S|) := by
      rw [show (y i : ℂ) * Y - A * X = ((y i : ℂ)-A) * Y + A * (Y-X) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul, show ‖Y‖ = 1 by simp [Y, norm_prod], mul_one,
        show ‖A‖ = |a| by simp [A]]
      exact (add_le_add (triplePhase_one _ _) (mul_le_mul_of_nonneg_left ih (abs_nonneg _))).trans_eq
        (by dsimp [a]; ring)
    convert e using 3
    dsimp [X,A,a,Y]
    ring

end FlatteningBorderRank.RealExample
