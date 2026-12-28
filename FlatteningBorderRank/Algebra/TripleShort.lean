module

public import FlatteningBorderRank.Algebra.TriplePeak

/-! # The critical inequality for a phase spread of at most a full turn -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real

variable {x y : ℂ} {t u v : ℝ}

theorem tripleShort_core {p L V k m : ℝ} (hp : 0 < p) (hV : 0 ≤ V) (hm : 0 ≤ m)
    (hs : L ≤ k*V-m) (hs' : L ≤ k*p-m)
    (hk : k*p ≤ 2*m) (ha : 2*(k*p-m) ≤ tripleCritical*p^2) :
    2*L ≤ tripleCritical*V^2 := by
  rcases le_total p V with h|h
  · exact (mul_le_mul_of_nonneg_left hs' (by norm_num : (0:ℝ) ≤ 2)).trans
      (ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 2) tripleCritical_pos.le))
  have he : 0 ≤ m*(p+V)-k*p*V := by
    nlinarith only [mul_nonneg hm (sub_nonneg.mpr h),mul_le_mul_of_nonneg_right hk hV]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith only [mul_nonneg (sub_nonneg.mpr h) he, mul_le_mul_of_nonneg_right hs (sq_nonneg p),
    mul_le_mul_of_nonneg_right ha (sq_nonneg V)]

theorem tripleShort_cross {b : ℝ} (hb : π/3 ≤ b) (hp : b ≤ 2*π/3)
    (he : √3*sin b = 2*(1+cos b)) :
    1-cos b ≤ 2*tripleCritical*b^2 := by
  have hm : 0 < 1+cos b := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ b)
      le_rfl (by linarith [pi_pos] : b < π)
    rw [cos_pi] at h
    linarith
  have h₁ : 3*(1-cos b) = 4*(1+cos b) := by
    apply mul_right_cancel₀ hm.ne'
    have h₂ := congrArg (· ^ 2) he
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₂
    linarith only [h₂,sin_sq_add_cos_sq b]
  linarith only [he,h₁,tripleRatio_bound hb hp]

theorem tripleShort_far (ht : π/3 ≤ t) (hp : t ≤ π)
    (hc : ¬ (t ≤ 2*π/3 ∧ √3*sin t ≤ 2*(1+cos t))) :
    1-cos t ≤ 2*tripleCritical*t^2 := by
  let f (x : ℝ) := √3*sin x - 2*(1+cos x)
  let r := min t (2*π/3)
  have hl : π/3 ≤ r := le_min ht (by linarith [pi_pos])
  have ha : f (π/3) ≤ 0 := by
    unfold f
    rw [sin_pi_div_three,cos_pi_div_three]
    linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hr : 0 ≤ f r := by
    rcases le_total t (2*π/3) with h|h
    · rw [show r = t from min_eq_left h]
      exact sub_nonneg.mpr (not_le.mp (fun e => hc ⟨h,e⟩)).le
    · rw [show r = 2*π/3 from min_eq_right h]
      unfold f
      rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,sin_pi_sub,sin_pi_div_three,cos_pi_div_three]
      linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc hl
    (show ContinuousOn f _ by unfold f; fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨ha,hr⟩)
  have hbt := hb.2.trans (min_le_left _ _)
  have hbp := hb.2.trans (min_le_right _ _)
  have hb' : 0 < b := by linarith [hb.1,pi_pos]
  have ht' : 0 < t := by linarith [pi_pos]
  have hc' := tripleShort_cross hb.1 hbp (sub_eq_zero.mp he)
  have hm := tripleSin (show 0 < t/2 by positivity) (by linarith [pi_pos])
    (show 0 ≤ b/2 by positivity) (by linarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < t/2)] at hm
  have hsq := pow_le_pow_left₀
    (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]))
      (show 0 ≤ b/2 by positivity)) hm 2
  have hk (u : ℝ) : 1-cos u = 2*sin (u/2)^2 := by
    have he := cos_two_mul_eq_one_sub (u/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    linarith
  rw [hk b] at hc'
  rw [hk t]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb')
  linarith only [hsq,mul_le_mul_of_nonneg_right hc' (sq_nonneg t)]

theorem tripleS_small (hf : tripleFeasible x y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : u+v = 2*t) (hs : t ≤ π/3) : tripleS x y (-u) v ≤ 2 := by
  apply (tripleS_chord hf hu hv ht (by linarith [pi_pos])).trans
  have h := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2) ≤ t/2 by linarith [pi_pos])
    (show π/6 ≤ π/2 by linarith [pi_pos]) (by linarith)
  rw [sin_pi_div_six] at h
  linarith

theorem tripleShort (hf : tripleFeasible x y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : u+v = 2*t) (hp : t ≤ π) :
    2*(tripleS x y (-u) v-2) ≤ tripleCritical * tripleV x y (-u) v ^ 2 := by
  rcases le_total t (π/3) with h|h
  · exact le_trans (by linarith [tripleS_small hf hu hv ht h])
      (mul_nonneg tripleCritical_pos.le (sq_nonneg _))
  have ht' : 0 < t := by linarith [pi_pos]
  have ha := tripleS_short hf hu hv ht ht' hp
  by_cases hc : t ≤ 2*π/3 ∧ √3*sin t ≤ 2*(1+cos t)
  · have he : sin t/t*(√3*t) = √3*sin t := by field_simp
    refine tripleShort_core (show 0 < √3*t by positivity) (norm_nonneg _)
      (show 0 ≤ 1+cos t by linarith [neg_one_le_cos t])
      (show tripleS x y (-u) v-2 ≤ (sin t/t)*_ - _ by linarith) ?_ ?_ ?_
    · rw [he]
      linarith [tripleS_steiner hf hu hv ht h hc.1]
    · exact he.trans_le hc.2
    · rw [he,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      linarith only [tripleRatio_bound h hc.1]
  have hg := tripleShort_far h hp hc
  rcases hp.eq_or_lt with rfl|hp
  · rw [sin_pi,zero_div,zero_mul,cos_pi] at ha
    exact le_trans (by linarith) (mul_nonneg tripleCritical_pos.le (sq_nonneg _))
  have hm : 0 < 1+cos t := by
    have h := cos_lt_cos_of_nonneg_of_le_pi ht'.le le_rfl hp
    rw [cos_pi] at h
    linarith
  have hk : (sin t/t)^2 ≤ 2*tripleCritical*(1+cos t) := by
    rw [div_pow,div_le_iff₀ (by positivity : 0 < t^2)]
    linarith only [mul_le_mul_of_nonneg_right hg hm.le,sin_sq_add_cos_sq t]
  apply le_of_mul_le_mul_right _ hm
  linarith only [mul_le_mul_of_nonneg_right ha hm.le,
    mul_le_mul_of_nonneg_right hk (sq_nonneg (tripleV x y (-u) v)),
    sq_nonneg (sin t/t*tripleV x y (-u) v-2*(1+cos t))]

end FlatteningBorderRank.RealExample
