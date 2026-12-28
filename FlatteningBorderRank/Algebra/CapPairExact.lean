module

public import FlatteningBorderRank.Algebra.CapPairSlope

/-! # The exact two-term cost and saturation at every cap -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real SimApprox

variable {d : ℕ} {a b θ C B A : ℝ} {c : ℂ}

theorem pairCost_swap (d : ℕ) (C a b θ : ℝ) : pairCost d C a b θ = pairCost d C b a θ := by
  unfold pairCost pairPhase
  rw [show 2*a*b = 2*b*a by ring, add_comm (a^2)]

theorem pairCost_equal (a : ℝ) (ha : 0 ≤ a) (C : ℝ)
    (hθ : 0 ≤ θ) (hp : d*θ ≤ π) :
    pairCost d C a a θ = 2*a^2*(1-cos θ ^ d) - 4*C*a*sin (d*θ/2) := by
  have hs : 0 ≤ sin (d*θ/2) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have he : pairPhase d a a θ = (2*a*sin (d*θ/2))^2 := by
    rw [pairPhase, mul_pow, sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    ring
  rw [pairCost, he, sqrt_sq (by positivity)]
  ring

theorem pairWeight_max (hd : 3 ≤ d) (hC : 0 < C) (ha : C ≤ a) (hab : a ≤ b)
    (hb : b ≤ B) (hθ : 0 ≤ θ) (hp : d*θ ≤ π)
    (hm : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, ∀ r : ℝ,
      pairCost d C a b θ ≤ pairCost d C x y r) : a = B ∧ b = B := by
  have h₃ : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := by linarith
  have h₀ := hC.trans_le ha
  have h₁ := h₀.trans_le hab
  have ht : 0 < θ := by
    by_contra! hn
    have hz := le_antisymm hn hθ
    have hc : C ∈ Set.Icc 0 B := ⟨hC.le, ha.trans (hab.trans hb)⟩
    have hx := hm C hc C hc (π/d)
    have hy : d*(π/d) = π := mul_div_cancel₀ _ hd'.ne'
    have hq : 0 ≤ cos (π/d) := cos_nonneg_of_mem_Icc ⟨by
      linarith [show 0 < π/(d:ℝ) by positivity, pi_pos], by
      rw [div_le_iff₀ hd']; nlinarith [pi_pos]⟩
    rw [pairCost_equal C hC.le C (by positivity) hy.le, hy, sin_pi_div_two, hz,
      pairCost, pairPhase, mul_zero, cos_zero, one_pow,
      show a^2+b^2-2*a*b*1=(a-b)^2 by ring, sqrt_sq_eq_abs] at hx
    nlinarith only [hx, sq_nonneg (|a-b|-C), sq_abs (a-b), sq_pos_of_pos hC,
      mul_nonneg (sq_nonneg C) (pow_nonneg hq d)]
  have hs : 0 < pairPhase d a b θ := by
    have hc : cos (d*θ) < 1 := by
      simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hp (mul_pos hd' ht)
    unfold pairPhase
    nlinarith only [sq_nonneg (a-b), mul_lt_mul_of_pos_left hc (mul_pos h₀ h₁)]
  have hₐ : a ∈ Set.Icc 0 B := ⟨h₀.le,hab.trans hb⟩
  have hᵦ : b ∈ Set.Icc 0 B := ⟨h₁.le,hb⟩
  suffices h : B ≤ a from ⟨le_antisymm hₐ.2 h, le_antisymm hb (h.trans hab)⟩
  by_contra! h
  have hm' : IsMinOn (fun x => pairCost d C x b θ) (Set.Icc 0 B) a :=
    fun _ hx => hm _ hx b hᵦ θ
  have hu := pairWeight_stationary hs (hm'.isLocalMin (Icc_mem_nhds h₀ h))
  have hv := pairAngle_stationary (by omega : 0 < d) h₀ h₁ hs (hm a hₐ b hᵦ)
  have hl := pairStrict hd h₀ hab ht hp
  linarith only [mul_lt_mul_of_pos_left hl hC, congrArg (fun x => (a-b*cos θ ^ d)*x) hv,
    congrArg (fun x => cos θ ^ (d-1)*sin θ*x) hu]

theorem gap_pair_saturation (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 ≤ A)
    {w : Fin 2 → ℝ} {v : Fin 2 → Fin d → Circle}
    (hw : ∀ j, |w j| ≤ A * ‖c‖) (he : gapError c 2 (weightedSum w v) = gap d 2 c A)
    (j : Fin 2) : |w j| = A * ‖c‖ := by
  rcases le_total A 1 with h|h
  · exact gap_small_saturation (by omega) hc h hw he j
  have hl (i) : ‖c‖ ≤ |w i| := by
    simpa [min_eq_right h] using gap_weight_lower (by omega) hc hw he i
  obtain ⟨θ,hθ,hp,_,hm⟩ := pairMinimum (by omega) hc hA hw he
  rcases le_total |w 0| |w 1| with hab|hab
  · have ht := pairWeight_max hd (norm_pos_iff.mpr hc) (hl 0) hab (hw 1) hθ hp hm
    fin_cases j
    · exact ht.1
    · exact ht.2
  · have ht := pairWeight_max hd (norm_pos_iff.mpr hc) (hl 1) hab (hw 0) hθ hp
      (fun x hx y hy r => by
        rw [pairCost_swap _ _ |w 1|, pairCost_swap _ _ x]; exact hm y hy x hx r)
    fin_cases j
    · exact ht.2
    · exact ht.1

def pairGap (d : ℕ) (A θ : ℝ) : ℝ :=
  d + 2*A^2*(1-cos θ ^ d) - 4*A*sin (d*θ/2)

theorem pairGap_eq (hd : 2 ≤ d) (hc : c ≠ 0) (hA : 0 ≤ A)
    (hθ : 0 ≤ θ) (hp : d*θ ≤ π) :
    (sqF (T d c) + pairCost d ‖c‖ (A*‖c‖) (A*‖c‖) θ) / Complex.normSq c -
      binTail d 2 = pairGap d A θ := by
  have he : 2^(d-1) = binTail d 2 + d := by
    have h := binTail_diff (show 0 < d by omega)
    rw [binTail_zero (by omega), binTail_diff (show 1 < d by omega), Nat.choose_one_right,
      Nat.choose_zero_right, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h
    linarith
  have hn := norm_ne_zero_iff.mpr hc
  rw [pairCost_equal _ (by positivity) _ hθ hp, sqF_T (by omega), Complex.normSq_eq_norm_sq,
    he, pairGap]
  field_simp
  ring

/-- Two powers with opposite weights at the cap give the exact answer. -/
theorem gap_pair_exact (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 ≤ A) :
    IsLeast {g | ∃ θ : ℝ, 0 ≤ θ ∧ d*θ ≤ π ∧ pairGap d A θ = g} (gap d 2 c A) := by
  constructor
  · obtain ⟨w,v,hw,he⟩ := gap_attained d 2 c hA
    obtain ⟨θ,hθ,hp,hg,_⟩ := pairMinimum (by omega) hc hA hw he
    refine ⟨θ,hθ,hp,?_⟩
    rw [hg, gap_pair_saturation hd hc hA hw he 0, gap_pair_saturation hd hc hA hw he 1,
      pairGap_eq (by omega) hc hA hθ hp]
  · rintro _ ⟨θ,hθ,hp,rfl⟩
    rw [← pairGap_eq (by omega) hc hA hθ hp]
    exact (gap_le_symGap _ _ _ hA).trans (pairUpper (by omega) hA c
      ⟨by positivity, le_rfl⟩ ⟨by positivity,le_rfl⟩ θ)

end FlatteningBorderRank.RealExample
end
end
