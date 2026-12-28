module

public import FlatteningBorderRank.Algebra.TripleCost
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # One exceptional slot with the compensating angle spread over the others -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {n d : ℕ} {A : ℝ}

theorem tripleExp (x y : ℝ) : along (Circle.exp x) (Circle.exp y) = cos (x-y) := by
  simp [along,dir,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_sub]

def tripleRay (n : ℕ) (x : ℝ) : Fin (n+1) → Circle :=
  Fin.cons (α := fun _ => Circle) (Circle.exp x) (fun _ => Circle.exp (-x/n))

theorem tripleRay_phase (hn : 0 < n) (x : ℝ) : (∏ i, (tripleRay n x i : ℂ)) = 1 := by
  simp only [tripleRay,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,prod_const,card_univ,
    Fintype.card_fin,← Circle.coe_pow,← Circle.exp_natCast_mul,
    mul_div_cancel₀ (-x) (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0),← Circle.coe_mul,← Circle.exp_add]
  simp

theorem tripleRay_dot (n : ℕ) (x y : ℝ) :
    (∏ i, along (tripleRay n x i) (tripleRay n y i)) =
      cos (x-y) * cos ((x-y)/n) ^ n := by
  simp only [tripleRay,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,prod_const,card_univ,
    Fintype.card_fin,tripleExp,show -x/n - -y/n = -((x-y)/n) by ring,cos_neg]

theorem tripleTrial (hn : 0 < n) (hA : 0 < A) (x : ℝ) :
    tripleMin (n+1) A ≤ 3 + 4*cos x*cos (x/n)^n + 2*cos (2*x)*cos (2*x/n)^n := by
  refine (tripleMin_le (by omega) hA (fun _ => 1)
    (fun j => tripleRay n (![0,x,-x] j)) (by simp)).trans_eq ?_
  simp only [tripleCost,tripleNorm,tripleRay_phase hn,tripleRay_dot,Complex.one_re,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  simp [cos_neg,neg_div,← two_mul]
  ring

theorem tripleCos_lower (hn : 17 ≤ n) :
    3 - 2*√2 * cos (3*π/4/n)^n < 599/1000 := by
  have hs : (141421:ℝ)/100000 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hn' : (17:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have h : 3*π/4/n ≤ 3*3.1416/4/n := by gcongr; exact pi_lt_d4.le
  have hb : (0:ℝ) ≤ 3*π/4/n := by positivity
  have he : 1-(3*3.1416/4/n)^2/2 ≤ cos (3*π/4/n) :=
    le_trans (by gcongr) one_sub_sq_div_two_le_cos
  have h₁ : 0 ≤ 1-(3*(3.1416:ℝ)/4/n)^2/2 := by
    have hh : 3*(3.1416:ℝ)/4/n ≤ 1 := (div_le_iff₀ h₀).mpr (by linarith)
    nlinarith [show (0:ℝ) ≤ 3*(3.1416:ℝ)/4/n by positivity]
  suffices hu : (12005:ℝ)/10000/(141421/100000) < cos (3*π/4/n)^n by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 141421/100000)] at hu
    nlinarith [mul_le_mul_of_nonneg_right hs.le (pow_nonneg (h₁.trans he) n)]
  rcases eq_or_lt_of_le hn with hn|hn
  · subst n
    let x := 3*π/4/17
    have hx : x/4 ≤ (3*3.1416/4/17)/4 := by unfold x; gcongr; exact pi_lt_d4.le
    let a := 1 - ((3*(3.1416:ℝ)/4/17)/4)^2/2
    have h₂ : a ≤ cos (x/4) := by
      refine le_trans ?_ (one_sub_sq_div_two_le_cos (x := x/4))
      unfold a
      have : 0 ≤ x := by unfold x; positivity
      gcongr
    have h₃ : 2*a^2-1 ≤ cos (x/2) := by
      rw [show x/2 = 2*(x/4) by ring,cos_two_mul]
      gcongr
    have h₄ : 2*(2*a^2-1)^2-1 ≤ cos x := by
      conv => rhs; rw [show x = 2*(x/2) by ring,cos_two_mul]
      gcongr
    norm_num
    exact lt_of_lt_of_le (by norm_num [a]) (pow_le_pow_left₀ (by norm_num [a]) h₄ 17)
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ h₁ he n)
  by_cases hn₁ : n = 18
  · subst n; norm_num
  have hn₂ : (19:ℝ) ≤ n := by exact_mod_cast (by omega : 19 ≤ n)
  rw [sub_eq_add_neg]
  refine lt_of_lt_of_le ?_ (one_add_mul_le_pow (by linarith) n)
  field_simp
  linarith

theorem tripleMin_finite (hd : 18 ≤ d) (hA : 0 < A) : tripleMin d A < 599/1000 := by
  cases d with
  | zero => omega
  | succ n =>
    refine (tripleTrial (by omega) hA (3*π/4)).trans_lt ?_
    rw [show cos (3*π/4) = -(√2/2) by
      rw [show 3*π/4 = π - π/4 by ring,cos_pi_sub,cos_pi_div_four],
      show cos (2*(3*π/4)) = 0 by
        rw [show 2*(3*π/4) = π/2 + π by ring,cos_add_pi,cos_pi_div_two,neg_zero]]
    linarith [tripleCos_lower (by omega : 17 ≤ n)]

end FlatteningBorderRank.RealExample
