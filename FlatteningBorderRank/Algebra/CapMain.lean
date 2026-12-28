module

public import FlatteningBorderRank.Algebra.CapParity
public import FlatteningBorderRank.Algebra.CapUniform
public import FlatteningBorderRank.Algebra.CapElementary
public import FlatteningBorderRank.Algebra.CapExamples

/-! # Exact active terms and analytic excess for large finite caps -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

variable {d k : ℕ} {c : ℂ}

theorem capActive_count (hk : 2 ≤ k) :
    (univ.filter (fun j : Fin k => capActive j)).card = if k = 2 then 2 else k-2 := by
  rcases hk.eq_or_lt with rfl | h
  · simp [capActive]
  obtain _ | n := k
  · omega
  have hn : 2 ≤ n := by omega
  have he : (univ.filter (fun j : Fin (n+1) => capActive j)) =
      (univ.erase (0 : Fin (n+1))).erase (Fin.last n) := by
    ext j
    simp [capActive_succ hn, and_comm]
  have hne : Fin.last n ≠ 0 := by simp; omega
  rw [he, card_erase_of_mem (by simp [hne]), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, ite_eq_right (by omega : n+1 ≠ 2)]
  omega

/-- The same analytic nodes and scaled signed weights serve all global
minima, with no choice of a permutation or frame in the functions themselves. -/
theorem gap_profiles (hk : 2 ≤ k) (hkd : k < d) :
    ∃ b y : ℝ → Fin k → ℝ, AnalyticAt ℝ b 0 ∧ AnalyticAt ℝ y 0 ∧
      (∀ i, b 0 i = (nodeDen (optNodes k) i)⁻¹) ∧ y 0 = optNodes k ∧
      ∀ᶠ A in atTop, let s := gapScale k A ^ 2
        StrictAnti (y s) ∧ ∀ c : ℂ, c ≠ 0 → ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
          (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
          ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle), gapPhase c u (k-1) = 1 ∧
            CapAligned c A (gapScale k A) w v e u (b s) (y s) ∧
            ∀ j, |w (e j)| = A * ‖c‖ ↔ capActive j := by
  obtain ⟨B⟩ := capBranch hk hkd
  obtain ⟨b,hb,h₀,hb'⟩ := B.weights_analytic hk
  refine ⟨b,fun s => (B.X s).1,hb,analyticAt_fst.comp B.analytic,h₀,
    congrArg Prod.fst B.base,?_⟩
  filter_upwards [B.saturation_uniform hk hkd, (gapScale_tendsto hk).eventually hb'] with A h he
  dsimp only
  rw [he]
  exact h

/-- At two terms both budgets are tight. For larger k precisely the
interior coefficients in the common decreasing ordering are tight. -/
theorem gap_saturation (hk : 2 ≤ k) (hkd : k < d) :
    ∀ᶠ A in atTop, ∃ b y : Fin k → ℝ, StrictAnti y ∧
    ∀ c : ℂ, c ≠ 0 → ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle), gapPhase c u (k-1) = 1 ∧
        CapAligned c A (gapScale k A) w v e u b y ∧
        (∀ j, |w (e j)| = A * ‖c‖ ↔ capActive j) ∧
        (univ.filter (fun j => |w j| = A * ‖c‖)).card =
          if k = 2 then 2 else k-2 := by
  obtain ⟨b,y,_,_,_,_,h⟩ := gap_profiles hk hkd
  filter_upwards [h] with A ha
  refine ⟨b ((gapScale k A)^2),_,ha.1,fun c hc w v hw he => ?_⟩
  obtain ⟨e,u,hp,hal,hh⟩ := ha.2 c hc w v hw he
  refine ⟨e,u,hp,hal,hh,?_⟩
  rw [← capActive_count hk, eq_comm]
  exact card_equiv e fun j => by simp [hh]

/-- Both minima are given by one real analytic function of the squared
step, independent of the nonzero amplitude. -/
theorem gap_analytic (hk : 2 ≤ k) (hkd : k < d) :
    ∃ F R : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ AnalyticAt ℝ R 0 ∧
      (∀ s, F s = ↑(d.choose (k+1)) * V k * s + capB d k * s^2 + s^3 * R s) ∧
      ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 → gap d k c A = F ((gapScale k A)^2) ∧
        symGap d k c A = F ((gapScale k A)^2) := by
  obtain ⟨B⟩ := capBranch hk hkd
  obtain ⟨R,hR,h⟩ := B.expansion hk hkd
  exact ⟨B.F,R,B.analyticValue,hR,h,B.minimum_uniform hk hkd⟩

/-- The sixth-order bound follows from the same analytic remainder.
The same bound and threshold work for all nonzero amplitudes. -/
theorem gap_sixth (hk : 2 ≤ k) (hkd : k < d) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 →
      gap d k c A = symGap d k c A ∧
      |gap d k c A - (↑(d.choose (k+1)) * V k * gapScale k A ^ 2 +
        capB d k * gapScale k A ^ 4)| ≤ D * gapScale k A ^ 6 := by
  obtain ⟨F,R,_,hR,hf,h⟩ := gap_analytic hk hkd
  refine ⟨|R 0|+1, by positivity, ?_⟩
  have hs : Tendsto (fun A => (gapScale k A)^2) atTop (𝓝 0) := by
    simpa using (gapScale_tendsto hk).pow 2
  have hr := (hR.continuousAt.tendsto.comp hs).abs.eventually_lt_const (lt_add_one _)
  filter_upwards [hr,h] with A hr' ho
  intro c hc
  have ha := ho c hc
  refine ⟨ha.1.trans ha.2.symm,?_⟩
  have hpos : 0 ≤ gapScale k A ^ 6 := by positivity
  rw [ha.1, hf, ← pow_mul, ← pow_mul, add_sub_cancel_left, abs_mul,
    show 2*3 = (6:ℕ) by decide, abs_of_nonneg hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right hr'.le hpos

/-- At d=3, k=2 the step is the reciprocal cap. -/
theorem gap_three_two_sixth (hc : c ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ A in atTop,
      |gap 3 2 c A - (1/(2*A^2) + 1/(4*A^4))| ≤ D/A^6 := by
  obtain ⟨D,hD,h⟩ := gap_sixth (k := 2) (d := 3) (by decide) (by decide)
  refine ⟨D,hD,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with A hA hp
  have ht := gapScale_pow (k := 2) le_rfl hp
  norm_num at ht
  have he := (hA c hc).2
  rw [ht, capB_examples.1.1, capB_examples.1.2, inv_pow, inv_pow, inv_pow] at he
  rw [show 1 / (2*A^2) = (1:ℝ)/2 * (A^2)⁻¹ by ring,
    show 1 / (4*A^4) = (1:ℝ)/4 * (A^4)⁻¹ by ring, div_eq_mul_inv D]
  exact he

end FlatteningBorderRank.RealExample
end
end
