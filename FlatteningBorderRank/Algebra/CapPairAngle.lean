module

public import FlatteningBorderRank.Algebra.CapPairExact

/-! # A single scalar equation for the optimal angle -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real SimApprox

variable {d : ℕ} {x y θ A : ℝ} {c : ℂ}

theorem pairTangent (hd : 3 ≤ d) (hx : 0 ≤ x) (hp : d*x ≤ π) :
    (d-1:ℝ)*sin x*cos (d*x/2) ≤ d/2*sin (d*x/2)*cos x := by
  have h₃ : (3:ℝ) ≤ d := by exact_mod_cast hd
  let z := d*x/2
  let t := z-x
  have ht : 0 ≤ t := by unfold t z; nlinarith
  have hz : z ≤ π/2 := by unfold z; linarith
  have hs := sin_nonneg_of_nonneg_of_le_pi hx (by unfold t at ht; linarith [pi_pos])
  have hc : 0 ≤ cos z := cos_nonneg_of_mem_Icc ⟨by unfold t at ht; linarith [pi_pos], hz⟩
  have hc' := cos_pos_of_mem_Ioo (show x/2 ∈ Set.Ioo (-(π/2)) (π/2) by
    unfold t at ht; constructor <;> linarith [pi_pos])
  have hy := pairSin (d-2) (x := x/2) (by positivity) (by unfold t at ht; linarith [pi_pos]) (by
    rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; linarith)
  rw [show (↑(d-2) : ℝ)*(x/2) = t by
    rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; unfold t z; ring,
    Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat] at hy
  have he : (d-2:ℝ)*sin x*cos z ≤ 2*sin t := by
    have hc'' := cos_le_cos_of_nonneg_of_le_pi ht (show z ≤ π by linarith [pi_pos])
      (by unfold t; linarith)
    have hn : 0 ≤ (d-2:ℝ)*sin (x/2) := mul_nonneg (by linarith)
      (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by unfold t at ht; linarith [pi_pos]))
    have h := (mul_le_mul_of_nonneg_left hc'' hn).trans hy
    have hb := mul_le_mul_of_nonneg_left h hc'.le
    have h₁ := sin_nonneg_of_nonneg_of_le_pi ht (by unfold t; linarith [pi_pos])
    rw [show sin x = 2*sin (x/2)*cos (x/2) by
      rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
    linarith only [hb, mul_le_mul_of_nonneg_right (cos_sq_le_one (x/2)) h₁]
  rw [show t = z-x from rfl,sin_sub] at he
  change _ * sin x*cos z ≤ (d:ℝ)/2*sin z*cos x
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d),
    mul_nonneg (sq_nonneg ((d:ℝ)-2)) (mul_nonneg hs hc)]

theorem pairRatio_antitone (hd : 3 ≤ d) :
    AntitoneOn (fun x => cos (d*x/2) / cos x ^ (d-1)) (Set.Icc 0 (π/d)) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : 0 < (d:ℝ) := by linarith
  have hh (x : ℝ) (hx : x ∈ Set.Icc 0 (π/d)) :
      DifferentiableAt ℝ (fun x => cos (d*x/2) / cos x ^ (d-1)) x ∧
      deriv (fun x => cos (d*x/2) / cos x ^ (d-1)) x ≤ 0 := by
    have hp := (le_div_iff₀' h₀).mp hx.2
    have hc : 0 < cos x := cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1,pi_pos], by nlinarith [hx.1,pi_pos]⟩
    have hr := hasDerivAt_id' x
    have hf := (((hr.const_mul (d:ℝ)).div_const 2).cos).div (hr.cos.pow (d-1))
      (pow_pos hc (d-1)).ne'
    refine ⟨hf.differentiableAt, ?_⟩
    rw [show deriv (fun x => cos (d*x/2) / cos x ^ (d-1)) x = _ from hf.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    simp only [Pi.pow_apply, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [show cos x ^ (d-1) = cos x ^ (d-1-1) * cos x by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d-1)]]
    linarith only [mul_le_mul_of_nonneg_left (pairTangent hd hx.1 hp) (pow_pos hc (d-1-1)).le]
  exact antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx => (hh x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hh x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (hh x (interior_subset hx)).2)

theorem pairRoot_unique (hd : 3 ≤ d) (hA : 0 < A) (hx : 0 ≤ x) (hx' : d*x ≤ π)
    (hy : 0 ≤ y) (hy' : d*y ≤ π)
    (he : A*cos x ^ (d-1)*sin x = cos (d*x/2))
    (hf : A*cos y ^ (d-1)*sin y = cos (d*y/2)) : x = y := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have ha (t : ℝ) (ht : 0 ≤ t) (ht' : d*t ≤ π) (hg : A*cos t ^ (d-1)*sin t = cos (d*t/2)) :
      cos (d*t/2) / cos t ^ (d-1) = A*sin t := by
    have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by nlinarith [pi_pos]⟩
    rw [← hg, div_eq_iff (pow_pos hc _).ne']; ring
  have hl : x ∈ Set.Icc 0 (π/d) := ⟨hx,(le_div_iff₀' hp).mpr hx'⟩
  have hr : y ∈ Set.Icc 0 (π/d) := ⟨hy,(le_div_iff₀' hp).mpr hy'⟩
  rcases lt_trichotomy x y with h|h|h
  · have h₁ := pairRatio_antitone hd hl hr h.le
    dsimp only at h₁
    rw [ha _ hx hx' he, ha _ hy hy' hf] at h₁
    exact False.elim ((sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos])
      (by nlinarith [pi_pos]) h).not_ge ((mul_le_mul_iff_right₀ hA).mp h₁))
  · exact h
  · have h₁ := pairRatio_antitone hd hr hl h.le
    dsimp only at h₁
    rw [ha _ hx hx' he, ha _ hy hy' hf] at h₁
    exact False.elim ((sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos])
      (by nlinarith [pi_pos]) h).not_ge ((mul_le_mul_iff_right₀ hA).mp h₁))

theorem pairGap_upper (hd : 2 ≤ d) (hc : c ≠ 0) (hA : 0 ≤ A) (θ : ℝ) :
    gap d 2 c A ≤ pairGap d A θ := by
  have h := (gap_le_symGap d 2 c hA).trans (pairUpper (by omega) hA c
    (a := A*‖c‖) (b := A*‖c‖) ⟨by positivity, le_rfl⟩ ⟨by positivity,le_rfl⟩ θ)
  refine h.trans ?_
  have he : 2^(d-1) = binTail d 2 + d := by
    have h' := binTail_diff (show 0 < d by omega)
    rw [binTail_zero (by omega), binTail_diff (show 1 < d by omega), Nat.choose_one_right,
      Nat.choose_zero_right, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h'
    linarith
  have hq : pairPhase d (A*‖c‖) (A*‖c‖) θ = (2*(A*‖c‖)*sin (d*θ/2))^2 := by
    rw [pairPhase, mul_pow _ (sin _), sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    ring
  have hn := norm_pos_iff.mpr hc
  rw [pairCost, hq, sqrt_sq_eq_abs, sqF_T (by omega), Complex.normSq_eq_norm_sq, he, pairGap,
    sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos hn)]
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self (2*(A*‖c‖)*sin (d*θ/2))) hn.le]

theorem pairGap_root (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A)
    (he : pairGap d A θ = gap d 2 c A) :
    A*cos θ ^ (d-1)*sin θ = cos (d*θ/2) := by
  have hm : IsLocalMin (pairGap d A) θ :=
    Filter.Eventually.of_forall (fun _ => he.le.trans (pairGap_upper (by omega) hc hA.le _))
  have ht := hasDerivAt_id' θ
  have hf := hm.hasDerivAt_eq_zero
    (((((ht.cos.pow d).const_sub 1).const_mul (2*A^2)).const_add (d:ℝ)).sub
      ((((ht.const_mul (d:ℝ)).div_const 2).sin).const_mul (4*A)))
  apply mul_left_cancel₀ (show (d:ℝ)*A ≠ 0 from mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hA.ne')
  linarith only [hf]

theorem gap_pair_angle (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A) :
    ∃ θ : ℝ, 0 < θ ∧ d*θ < π ∧ pairGap d A θ = gap d 2 c A ∧
      ∀ x : ℝ, 0 ≤ x → d*x ≤ π →
        (A*cos x ^ (d-1)*sin x = cos (d*x/2) ↔ x = θ) := by
  obtain ⟨θ,h₀,hp,he⟩ := (gap_pair_exact hd hc hA.le).1
  have hr := pairGap_root hd hc hA he
  have ht : 0 < θ := by
    by_contra! h
    rw [le_antisymm h h₀] at hr
    simp at hr
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hc' : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by nlinarith [pi_pos]⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi ht (by nlinarith [pi_pos])
  refine ⟨θ,ht,lt_of_le_of_ne hp ?_,he,fun x hx hx' => ⟨fun h =>
    pairRoot_unique hd hA hx hx' h₀ hp h hr, by rintro rfl; exact hr⟩⟩
  intro h
  rw [h,cos_pi_div_two] at hr
  exact (show 0 < A*cos θ ^ (d-1)*sin θ by positivity).ne' hr

end FlatteningBorderRank.RealExample
end
end
