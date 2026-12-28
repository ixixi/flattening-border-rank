module

public import FlatteningBorderRank.Algebra.GapSample

/-! # The upper bound for bounded coefficients from signed symmetric powers -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology Finset

variable {d k : ℕ} {c : ℂ} {y : Fin k → ℝ} {f : ℕ → ℝ} {m : ℕ}

/-- At weight k the centered moment kills the linear term. Above k,
only weight k+1 has a nonzero coefficient at second order. -/
theorem sampleValue_quadratic (hk : 2 ≤ k) (hi : Function.Injective y)
    (hc : ∑ j, y j = 0) (hf : f (k-2) = 0) (hm : k ≤ m) :
    ∃ q : ℝ → ℝ, Continuous q ∧
      (q 0 = if m = k+1 then f (k-1) * ((∑ j, y j ^ 2) / 2) else 0) ∧
      ∀ h : ℝ, h ≠ 0 → sampleValue y f h m = h^2 * q h := by
  let R (h : ℝ) := ∑ j, sampleRest y f h j * y j ^ m
  have hR : Continuous R := by unfold R sampleRest; fun_prop
  rcases hm.eq_or_lt with h | h
  · subst m
    refine ⟨fun h => h * R h, by fun_prop, by simp, ?_⟩
    intro h hh
    rw [sampleValue_high hk hi hf hh le_rfl, nodeMoment_k hk hi hc,
      show k-(k-1) = 1 by omega, pow_one]
    unfold R
    ring
  let T := f (k-1) * ∑ j, (nodeDen y j)⁻¹ * y j ^ m
  refine ⟨fun h => h ^ (m-(k+1)) * (T + h^2 * R h), by fun_prop, ?_, ?_⟩
  · by_cases he : m = k+1
    · subst m
      simp [T, nodeMoment_succ hk hi hc]
    · simp [he, zero_pow (by omega : m-(k+1) ≠ 0)]
  intro a ha
  rw [sampleValue_high hk hi hf ha h.le,
    show m-(k-1) = 2+(m-(k+1)) by omega, pow_add, mul_assoc]

theorem sampleValue_excess (hk : 2 ≤ k) (hi : Function.Injective y)
    (hc : ∑ j, y j = 0) (hf : f (k-2) = 0) (hs : f (k-1)^2 = 1)
    (ha : f (k+1) = -f (k-1)) (hm : k ≤ m) :
    Tendsto (fun A =>
      let Y := sampleValue y f (sampleStep (gapScale k A)) m
      (Y^2 - 2 * f m * Y) / gapScale k A ^ 2) atTop
      (𝓝 (if m = k+1 then ∑ j, y j ^ 2 else 0)) := by
  obtain ⟨q, hq, h0, he⟩ := sampleValue_quadratic hk hi hc hf hm
  let g (t : ℝ) := (1+t)^2 * q (sampleStep t)
  have hg : Continuous g := by unfold g sampleStep; fun_prop
  let r (t : ℝ) := t^2 * (g t)^2 - 2 * f m * g t
  have hr : Continuous r := by unfold r; fun_prop
  have hv : r 0 = if m = k+1 then ∑ j, y j ^ 2 else 0 := by
    simp only [r, g, sampleStep, zero_mul, h0]
    split
    · rename_i h
      rw [h, ha]
      linear_combination (∑ j, y j ^ 2) * hs
    · simp
  rw [← hv]
  apply ((hr.tendsto 0).comp (gapScale_tendsto hk)).congr'
  filter_upwards [eventually_gt_atTop 0] with A hA
  have ht := gapScale_pos k hA
  dsimp only [Function.comp_apply]
  rw [he _ (sampleStep_pos ht).ne', eq_div_iff (pow_ne_zero _ ht.ne')]
  unfold r g sampleStep
  ring

/-- The same phase choice works for all centered nodes. -/
theorem sample_phase (hd : 0 < d) (hc : c ≠ 0) (k : ℕ) :
    ∃ z : Circle, gapPhase c (fun _ : Fin d => z) k = 0 := by
  obtain ⟨z, hz⟩ := circle_pow_surjective hd
    (-Circle.ofConjDivSelf (c * Complex.I ^ k) (mul_ne_zero hc (pow_ne_zero _ Complex.I_ne_zero)))
  have ha : admissible c k (fun _ : Fin d => lineRoot z) := by
    rw [admissible_iff hc]
    simpa only [lineRoot_sq, prod_const, card_univ, Fintype.card_fin] using hz
  refine ⟨lineRoot z, ?_⟩
  unfold admissible at ha
  rw [gapPhase, ha, zero_div]

theorem sample_phase_values (hk : 2 ≤ k) (hc : c ≠ 0) (u : Fin d → Circle)
    (hz : gapPhase c u k = 0) :
    gapPhase c u (k-2) = 0 ∧ gapPhase c u (k-1)^2 = 1 ∧
      gapPhase c u (k+1) = -gapPhase c u (k-1) := by
  have h1 := gapPhase_two c u (k-2)
  have h2 := gapPhase_pair hc u (k-1)
  have h3 := gapPhase_two c u (k-1)
  rw [Nat.sub_add_cancel hk, hz] at h1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), hz] at h2
  rw [show k-1+2 = k+1 by omega] at h3
  exact ⟨by linarith, by simpa using h2, h3⟩

/-- For any centered distinct nodes, this explicit family has a scaled
excess tending to the binomial coefficient times their second moment sum. -/
theorem samplePower_limit (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hi : Function.Injective y) (hy : ∑ j, y j = 0)
    {z : Circle} (hz : gapPhase c (fun _ : Fin d => z) k = 0) :
    Tendsto (fun A => gapError c k (samplePower d c z y
      (gapPhase c (fun _ : Fin d => z)) (sampleStep (gapScale k A))) / gapScale k A ^ 2)
      atTop (𝓝 (↑(d.choose (k+1)) * ∑ j, y j ^ 2)) := by
  let u := fun _ : Fin d => z
  let f := gapPhase c u
  obtain ⟨hf, hs, ha⟩ := sample_phase_values hk hc u hz
  let s := univ.filter (fun S : Finset (Fin d) => k ≤ S.card)
  have hsum : (∑ S ∈ s, if S.card = k+1 then ∑ j, y j ^ 2 else 0) =
      ↑(d.choose (k+1)) * ∑ j, y j ^ 2 := by
    rw [← gap_sum_choose, show s = _ from rfl, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases he : S.card = k+1
    · simp [he]
    · simp [he]
  rw [← hsum]
  apply (tendsto_finsetSum s fun S hS =>
    sampleValue_excess hk hi hy hf hs ha (mem_filter.mp hS).2).congr'
  filter_upwards [eventually_gt_atTop 0] with A hA
  have hh := (sampleStep_pos (gapScale_pos k hA)).ne'
  dsimp only
  rw [gapError_expansion (by omega) (by omega) hc u, hz]
  simp only [u, sampleCoord hc, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  rw [sum_eq_zero (s := univ.filter (fun S : Finset (Fin d) => S.card < k)) (by
      intro S hS
      rw [sampleValue_low hi _ hh (mem_filter.mp hS).2, sub_self, zero_pow (by decide)]),
    zero_add, sum_div]

theorem symGap_upper_nodes (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hy : ∑ j, y j = 0) (hp : ∀ j, 1 ≤ |nodeDen y j|)
    {B : ℝ} (hB : ↑(d.choose (k+1)) * (∑ j, y j ^ 2) < B) :
    ∀ᶠ A in atTop, symGap d k c A / gapScale k A ^ 2 < B := by
  obtain ⟨z, hz⟩ := sample_phase (show 0 < d by omega) hc k
  obtain ⟨hf, hs, _⟩ := sample_phase_values hk hc _ hz
  have hu := samplePower_limit hk hkd hc (node_injective hp) hy hz
  filter_upwards [eventually_gt_atTop 0, scaledWeight_cap hk hp hf hs d,
    hu.eventually_lt_const hB] with A hA hcap hlt
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (samplePower_cap d c z hA.le hcap) (sq_nonneg _)) hlt

theorem symGap_upper (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) {B : ℝ}
    (hB : ↑(d.choose (k+1)) * V k < B) :
    ∀ᶠ A in atTop, symGap d k c A / gapScale k A ^ 2 < B :=
  symGap_upper_nodes hk hkd hc (optNodes_center hk) (optNodes_den hk) hB

end FlatteningBorderRank.RealExample
end
end
