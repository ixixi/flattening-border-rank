module

public import FlatteningBorderRank.Algebra.TripleSteiner
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! # Linear control of the phasor sum by the first moment -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real

variable {x y : ℂ} {u v t s : ℝ}

theorem tripleSin (ht : 0 < t) (hp : t ≤ π) (hs : 0 ≤ s) (hl : s ≤ t) :
    (sin t/t) * s ≤ sin s := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩ ⟨ht.le,hp⟩
    (sub_nonneg.mpr ((div_le_one ht).mpr hl)) (div_nonneg hs ht.le)
  simpa [div_mul_cancel₀ _ ht.ne', show sin t / t * s = s / t * sin t by ring] using h

theorem tripleSinc (ht : 0 < t) (hp : t ≤ π) : cos t ≤ (sin t/t)^2 := by
  rcases hp.eq_or_lt with rfl|hp
  · simp
  have hc : 0 < cos (t/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have h := le_tan (show 0 ≤ t/2 by linarith) (by linarith)
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at h
  have hs : (1+cos t)/2 ≤ sin t / t := by
    have h₁ := sin_two_mul (t/2)
    have h₂ := cos_two_mul (t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₁ h₂
    rw [le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right h hc.le, h₁, congrArg (t*·) h₂]
  nlinarith [sq_nonneg (cos t-1), neg_one_le_cos t]

def tripleLine (t s : ℝ) : ℂ := ↑(cos t) + ↑(sin t/t*s)*Complex.I

theorem tripleLine_dist (ht : 0 < t) (hp : t ≤ π) (hs : |s| ≤ t) :
    ‖tripleLine t s - (Circle.exp s : ℂ)‖ ≤ 1-cos t := by
  let k := sin t/t
  have hk : 0 ≤ k := div_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.le hp) ht.le
  have h₁ : (k*s)^2 ≤ k*s*sin s := by
    have h := mul_le_mul_of_nonneg_left (tripleSin ht hp (abs_nonneg s) hs)
      (mul_nonneg hk (abs_nonneg s))
    change k*|s| * (k*|s|) ≤ k*|s| * sin |s| at h
    rcases le_total 0 s with h'|h'
    · rw [abs_of_nonneg h'] at h; linarith
    · rw [abs_of_nonpos h', sin_neg] at h; linarith
  have h₂ : 2*cos t*(1-cos s) ≤ (k*s)^2 := by
    have hc : cos t ≤ k^2 := tripleSinc ht hp
    have hz : 1-s^2/2 ≤ cos s := one_sub_sq_div_two_le_cos
    linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (cos_le_one s)),
      mul_le_mul_of_nonneg_left hz (sq_nonneg k)]
  have h₃ : ‖tripleLine t s - (Circle.exp s : ℂ)‖^2 ≤ (1-cos t)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [tripleLine,Circle.coe_exp,Complex.sub_re,Complex.sub_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
    dsimp [k] at h₁ h₂
    linarith only [sin_sq_add_cos_sq s,h₁,h₂]
  nlinarith [cos_le_one t,norm_nonneg (tripleLine t s - (Circle.exp s : ℂ))]

theorem tripleS_line (hf : tripleFeasible x y) (ht : u+v = 2*t) (hs : u-v = 2*s)
    (ht' : 0 < t) :
    tripleS x y (-u) v ≤ ‖tripleLine t s - (Circle.exp s : ℂ)‖ +
      |sin t/t| * tripleV x y (-u) v := by
  rw [tripleS_center x y ht hs]
  have e : x * (Circle.exp (-t) : ℂ) + y * (Circle.exp t : ℂ) - (x+y) * (Circle.exp s : ℂ) =
      (x+y) * (tripleLine t s - (Circle.exp s : ℂ)) +
      (↑(sin t/t) * Complex.I) * (x * ↑(-u) + y * ↑v) := by
    have he (a : ℝ) : (Circle.exp a : ℂ) = ↑(cos a) + ↑(sin a) * Complex.I := by
      apply Complex.ext <;> simp only [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
        Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,
        Complex.mul_I_im,neg_zero,add_zero,zero_add]
    rw [he (-t),he t,cos_neg,sin_neg,tripleLine,show u = t+s by linarith,
      show v = t-s by linarith]
    push_cast
    field_simp
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hf.2.2) le_rfl

theorem tripleS_short (hf : tripleFeasible x y) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : u+v = 2*t)
    (ht' : 0 < t) (hp : t ≤ π) :
    tripleS x y (-u) v ≤ 1 - cos t + (sin t/t) * tripleV x y (-u) v := by
  let s := (u-v)/2
  have h := tripleS_line hf ht (show u-v = 2*s by dsimp [s]; ring) ht'
  rw [abs_of_nonneg (div_nonneg (sin_nonneg_of_nonneg_of_le_pi ht'.le hp) ht'.le)] at h
  exact h.trans (add_le_add (tripleLine_dist ht' hp
    (show |s| ≤ t by dsimp [s]; rw [abs_le]; constructor <;> linarith)) le_rfl)

theorem tripleS_long (hf : tripleFeasible x y) (ht : u+v = 2*t)
    (ht' : 0 < t) :
    tripleS x y (-u) v ≤ 2 - u*v*(sin t/t)^2/2 + |sin t/t| * tripleV x y (-u) v := by
  let s := (u-v)/2
  have hs : u-v = 2*s := by dsimp [s]; ring
  have he : ‖tripleLine t s‖ ^ 2 = 1-u*v*(sin t/t)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [tripleLine, Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
    rw [show u = t+s by linarith,show v = t-s by linarith]
    field_simp
    linear_combination t^2 * sin_sq_add_cos_sq t
  apply (tripleS_line hf ht hs ht').trans
  refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
  rw [Circle.norm_coe]
  linarith only [he, sq_nonneg (‖tripleLine t s‖-1)]

end FlatteningBorderRank.RealExample
