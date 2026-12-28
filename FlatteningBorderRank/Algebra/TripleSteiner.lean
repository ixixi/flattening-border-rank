module

public import FlatteningBorderRank.Algebra.TripleOrder

/-! # Bounding the sum of distances to three points on the unit circle -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real

variable {x y : ℂ} {u v t s : ℝ}

/-- The left and right phases are now symmetric about zero. -/
theorem tripleS_center (x y : ℂ) (ht : u+v = 2*t) (hs : u-v = 2*s) :
    tripleS x y (-u) v = ‖x * (Circle.exp (-t) : ℂ) + y * (Circle.exp t : ℂ) -
      (x+y) * (Circle.exp s : ℂ)‖ := by
  unfold tripleS
  conv => lhs; rw [← mul_one ‖_‖, ← Circle.norm_coe (Circle.exp s), ← norm_mul]
  rw [sub_mul,add_mul, mul_assoc, mul_assoc y, ← Circle.coe_mul, ← Circle.coe_mul,
    ← Circle.exp_add, ← Circle.exp_add, show -u+s = -t by linarith, show v+s = t by linarith]

theorem tripleSteiner_side {a l m : ℝ} (ha : 0 ≤ a) (hl : l^2 + m^2 = 1)
    (hm : 0 ≤ l - √3*m) (z : ℂ) (hz : z.re = a*(3-4*l^2))
    (hw : z.im = a*(√3-4*l*m)) :
    ‖z‖ = 2*a*(l-√3*m) := by
  have e : ‖z‖^2 = (2*a*(l-√3*m))^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz, hw]
    linear_combination 16*a^2*l^2*hl + a^2*(1-4*m^2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      - 12*a^2*hl
  nlinarith [norm_nonneg z, mul_nonneg (by positivity : 0 ≤ 2*a) hm]

/-- Use the point on the ray from the outer equilateral vertex to the middle phasor. -/
theorem tripleSteiner_point (ht : π/3 ≤ t) (hp : t ≤ 2*π/3) (hs : |s| ≤ t) :
    ∃ w : ℂ, ‖(Circle.exp (-t) : ℂ) - w‖ + ‖(Circle.exp t : ℂ) - w‖ +
      ‖(Circle.exp s : ℂ) - w‖ ≤ 1 - cos t + √3 * sin t := by
  let a := sin t / √3
  let q := cos t - √3 * sin t
  let c := cos s - q
  let b := sin s
  have h3 : 0 < √3 := by positivity
  have he : √3 * a = sin t := mul_div_cancel₀ _ h3.ne'
  have hq : q = cos t - 3*a := by
    dsimp [q]
    linear_combination √3*he - a * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  have hs₀ : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have ha : 0 < a := div_pos hs₀ h3
  have hC : cos t ≤ cos s := by
    rw [← cos_abs s]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hs
  have hk : cos t ≤ a := by
    have h := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/3) (by linarith [pi_pos]) ht
    rw [cos_pi_div_three] at h
    have h' := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ t by linarith [pi_pos])
      (show 2*π/3 ≤ π by linarith [pi_pos]) hp
    rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at h'
    have he' : sin t ^ 2 = 3*a^2 := by
      rw [← he,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith [sin_sq_add_cos_sq t]
  have hy : 0 ≤ c - √3*|b| := by
    have e := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ |s| + π/3 by positivity)
      (show t+π/3 ≤ π by linarith) (add_le_add_left hs _)
    have eb : sin |s| = |sin s| := by
      have h : 0 ≤ sin |s| :=
        sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
      rw [← abs_of_nonneg h]
      rcases le_total 0 s with hs|hs
      · rw [abs_of_nonneg hs]
      · rw [abs_of_nonpos hs, sin_neg, abs_neg]
    rw [cos_add, cos_add, cos_pi_div_three, sin_pi_div_three, eb, cos_abs] at e
    dsimp [b,c,q]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  let z : ℂ := (Circle.exp s : ℂ) - ↑q
  have hzr : z.re = c := by simp [z,c,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  have hzi : z.im = b := by simp [z,b,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  have hd : 0 < ‖z‖ := lt_of_lt_of_le (by rwa [hzr]) (Complex.re_le_norm z)
  have hd' : ‖z‖^2 = c^2 + b^2 := by rw [Complex.sq_norm, Complex.normSq_apply, hzr,hzi]; ring
  let l := c / ‖z‖
  let m := b / ‖z‖
  have hl : l^2 + m^2 = 1 := by
    rw [show l = _ from rfl, show m = _ from rfl, div_pow,div_pow, ← add_div, ← hd',
      div_self (sq_pos_of_pos hd).ne']
  have hM : √3 * |m| ≤ l := by
    dsimp [m,l]
    rw [abs_div,abs_of_pos hd, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hN : 4*a*l ≤ ‖z‖ := by
    dsimp [l]
    rw [← mul_div_assoc, div_le_iff₀ hd, ← pow_two, hd']
    have h : c^2+b^2 - 4*a*c = 2*(cos s - cos t)*(a-cos t) := by
      dsimp [c,b]
      rw [hq]
      have he' : sin t ^ 2 = 3*a^2 := by
        rw [← he,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      linarith only [sin_sq_add_cos_sq s, sin_sq_add_cos_sq t, he']
    linarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hk)]
  let w : ℂ := ↑q + ↑(4*a*l/‖z‖) * z
  have hw : w.re = q + 4*a*l^2 := by
    simp only [w,Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,hzr,l]
    ring
  have hwi : w.im = 4*a*l*m := by
    simp only [w,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_ofReal_mul,hzi,m]
    ring
  have h₁ : ‖(Circle.exp s : ℂ) - w‖ = ‖z‖ - 4*a*l := by
    rw [show (Circle.exp s : ℂ) - w = ↑(1-4*a*l/‖z‖) * z by
      unfold w z; simp only [Complex.ofReal_sub,Complex.ofReal_one]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr hN)), sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
  have h₂ : ‖(Circle.exp t : ℂ) - w‖ = 2*a*(l-√3*m) :=
    tripleSteiner_side ha.le hl (by linarith [mul_le_mul_of_nonneg_left (le_abs_self m) h3.le]) _
      (by rw [Complex.sub_re, Circle.coe_exp,Complex.exp_ofReal_mul_I_re,hw]; linarith)
      (by rw [Complex.sub_im, Circle.coe_exp,Complex.exp_ofReal_mul_I_im,hwi]; linarith)
  have h₃ : ‖(Circle.exp (-t) : ℂ) - w‖ = 2*a*(l-√3*(-m)) := by
    rw [← Complex.norm_conj]
    refine tripleSteiner_side ha.le (by simpa using hl : l^2 + (-m)^2 = 1)
      (by linarith [mul_le_mul_of_nonneg_left (neg_le_abs m) h3.le]) _ ?_ ?_
    · rw [Complex.conj_re,Complex.sub_re,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,cos_neg,hw]
      linarith
    · rw [Complex.conj_im,Complex.sub_im,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,sin_neg,hwi]
      linarith
  have hd₁ : ‖z‖ ≤ 1-q := by
    refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe, Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : q ≤ 0)]
    linarith
  refine ⟨w,?_⟩
  rw [h₁,h₂,h₃]
  change ‖z‖ ≤ 1-(cos t-√3*sin t) at hd₁
  linarith only [hd₁]

theorem tripleS_steiner (hf : tripleFeasible x y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : u+v = 2*t) (hl : π/3 ≤ t) (hp : t ≤ 2*π/3) :
    tripleS x y (-u) v ≤ 1 - cos t + √3*sin t := by
  let s := (u-v)/2
  obtain ⟨w,hw⟩ := tripleSteiner_point hl hp (show |s| ≤ t by dsimp [s]; rw [abs_le]; constructor <;> linarith)
  rw [tripleS_center x y ht (by dsimp [s]; ring : u-v = 2*s)]
  rw [show x * (Circle.exp (-t) : ℂ) + y * (Circle.exp t : ℂ) - (x+y) * (Circle.exp s : ℂ) =
    x * ((Circle.exp (-t) : ℂ)-w) + y * ((Circle.exp t : ℂ)-w) -
      (x+y) * ((Circle.exp s : ℂ)-w) by ring]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
  rw [norm_mul,norm_mul,norm_mul]
  exact (add_le_add (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hf.1)
    (mul_le_of_le_one_left (norm_nonneg _) hf.2.1))
    (mul_le_of_le_one_left (norm_nonneg _) hf.2.2)).trans hw

end FlatteningBorderRank.RealExample
