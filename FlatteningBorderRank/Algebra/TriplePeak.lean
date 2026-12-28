module

public import FlatteningBorderRank.Algebra.TripleLine

/-! # The critical ratio attained by a triangle -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real Set

def tripleRatio (t : ℝ) : ℝ := 2*(√3*sin t-1-cos t)/(3*t^2)

def tripleCritical : ℝ := sSup (tripleRatio '' Icc (π/3) (2*π/3))

theorem triplePeak :
    IsGreatest (tripleRatio '' Icc (π/3) (2*π/3)) tripleCritical := by
  have hc : ContinuousOn tripleRatio (Icc (π/3) (2*π/3)) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have ht : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    positivity
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMaxOn
    ⟨π/2,by constructor <;> linarith [pi_pos]⟩ hc
  have hu : IsGreatest (tripleRatio '' Icc (π/3) (2*π/3)) (tripleRatio t) := by
    refine ⟨⟨_,ht,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact h hx
  rwa [tripleCritical, hu.csSup_eq]

theorem tripleCritical_test : 4/21 < tripleCritical := by
  have h := triplePeak.2 ⟨π/2,by constructor <;> linarith [pi_pos],rfl⟩
  refine lt_of_lt_of_le ?_ h
  rw [tripleRatio, sin_pi_div_two, cos_pi_div_two, lt_div_iff₀ (by positivity)]
  have h₂ : (173:ℝ)/100 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  nlinarith [pi_lt_d4,pi_pos]

theorem tripleCritical_pos : 0 < tripleCritical := lt_trans (by norm_num) tripleCritical_test

theorem tripleRatio_bound {t : ℝ} (ht : π/3 ≤ t) (hp : t ≤ 2*π/3) :
    2*(√3*sin t-1-cos t) ≤ tripleCritical*(3*t^2) := by
  have h : 0 < t := by linarith [pi_pos]
  exact (div_le_iff₀ (by positivity : 0 < 3*t^2)).mp (triplePeak.2 ⟨t,⟨ht,hp⟩,rfl⟩)

theorem tripleEquilateral (t : ℝ) (ht : 0 ≤ t) (hp : t ≤ 2*π/3) :
    ∃ x y, tripleFeasible x y ∧ tripleV x y (-t) t ^ 2 = 3*t^2 ∧
      tripleS x y (-t) t = 1-cos t + √3*sin t := by
  let x : ℂ := ⟨1/2,-√3/2⟩
  let y : ℂ := ⟨1/2,√3/2⟩
  have h₃ : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he : x + y = 1 := by apply Complex.ext <;> simp [x,y] <;> ring
  have hx : ‖x‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [x]; linarith
  have hy : ‖y‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [y]; linarith
  refine ⟨x,y,⟨by nlinarith, by nlinarith, by simp [he]⟩,?_,?_⟩
  · rw [tripleV,Complex.sq_norm,Complex.normSq_apply]
    simp [x,y]
    linear_combination t^2 * h₃
  · have e : x * (Circle.exp (-t) : ℂ) + y * (Circle.exp t : ℂ) - (x+y) =
        ↑(cos t-√3*sin t-1) := by
      apply Complex.ext <;>
        simp only [x,y,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
          Complex.mul_re,Complex.mul_im,Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg,Complex.ofReal_re,Complex.ofReal_im] <;> ring
    rw [tripleS,e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos]
    · ring
    · have hs := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
      linarith [cos_le_one t,mul_nonneg (Real.sqrt_nonneg 3) hs]

theorem tripleCritical_attained :
    ∃ (x y : ℂ) (u v : ℝ), tripleFeasible x y ∧ 0 < tripleV x y u v ^ 2 ∧
      2*(tripleS x y u v-2) = tripleCritical * tripleV x y u v ^ 2 := by
  obtain ⟨t,⟨ht,hp⟩,he⟩ := triplePeak.1
  have ht' : 0 < t := by linarith [pi_pos]
  obtain ⟨x,y,hf,hv,hs⟩ := tripleEquilateral t ht'.le hp
  refine ⟨x,y,-t,t,hf,by rw [hv]; positivity,?_⟩
  rw [hs,hv,← he,tripleRatio,div_mul_cancel₀ _ (by positivity)]
  ring

end FlatteningBorderRank.RealExample
