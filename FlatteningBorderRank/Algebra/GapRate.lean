module

public import FlatteningBorderRank.Algebra.GapUpper

/-! # A one-sided bound on the remainder of the minimum excess

Write t for the cap to the power −1/(k−1). The smaller adjustment
h = t(1+B t²) still respects the cap for a sufficiently large fixed B.
The symmetric sample has excess C t² plus a continuous multiple of t⁴.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology Finset

variable {d k m : ℕ} {c : ℂ} {y : Fin k → ℝ} {f : ℕ → ℝ}

/-- At layers k and k+2 the target coordinate vanishes. The only cross
term below fourth order is the one in layer k+1. -/
theorem sampleValue_fourth (hk : 2 ≤ k) (hi : Function.Injective y)
    (hc : ∑ j, y j = 0) (hf : f (k-2) = 0) (hs : f (k-1)^2 = 1)
    (ha : f (k+1) = -f (k-1)) (hz : f k = 0) (hz' : f (k+2) = 0) (hm : k ≤ m) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ h : ℝ, h ≠ 0 →
      sampleValue y f h m ^ 2 - 2 * f m * sampleValue y f h m =
        h^2 * (if m = k+1 then ∑ j, y j ^ 2 else 0) + h^4 * r h := by
  obtain ⟨q, hq, _, he⟩ := sampleValue_quadratic hk hi hc hf hm
  let R (h : ℝ) := ∑ j, sampleRest y f h j * y j ^ m
  have hR : Continuous R := by unfold R sampleRest; fun_prop
  by_cases e : m = k+1
  · refine ⟨fun h => q h ^ 2 - 2 * f m * R h, by fun_prop, fun h hh => ?_⟩
    rw [ite_eq_left e, show sampleValue y f h m ^ 2 = (h^2*q h)^2 by rw [he _ hh],
      sampleValue_high hk hi hf hh hm, show m-(k-1) = 2 by omega]
    unfold R
    rw [e, ha, nodeMoment_succ hk hi hc]
    linear_combination h^2 * (∑ j, y j ^ 2) * hs
  by_cases h0 : f m = 0
  · refine ⟨fun h => q h ^ 2, by fun_prop, fun h hh => ?_⟩
    rw [ite_eq_right e, he _ hh, h0]
    ring
  have h3 : k+3 ≤ m := by
    have : m ≠ k := by rintro rfl; contradiction
    have : m ≠ k+2 := by rintro rfl; contradiction
    omega
  let T := f (k-1) * ∑ j, (nodeDen y j)⁻¹ * y j ^ m
  refine ⟨fun h => q h ^ 2 - 2 * f m * h^(m-(k+3)) * (T+h^2*R h), by fun_prop,
    fun h hh => ?_⟩
  rw [ite_eq_right e, show sampleValue y f h m ^ 2 = (h^2*q h)^2 by rw [he _ hh],
    sampleValue_high hk hi hf hh hm, show m-(k-1) = 4+(m-(k+3)) by omega, pow_add]
  unfold T R
  ring

theorem samplePower_fourth (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hi : Function.Injective y) (hy : ∑ j, y j = 0)
    {z : Circle} (hz : gapPhase c (fun _ : Fin d => z) k = 0) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ h : ℝ, h ≠ 0 →
      gapError c k (samplePower d c z y (gapPhase c (fun _ : Fin d => z)) h) =
        h^2 * (↑(d.choose (k+1)) * ∑ j, y j ^ 2) + h^4 * r h := by
  let u := fun _ : Fin d => z
  let f := gapPhase c u
  obtain ⟨hf, hs, ha⟩ := sample_phase_values hk hc u hz
  have hz' : f (k+2) = 0 := (gapPhase_two c u k).trans (by rw [show gapPhase c u k = 0 from hz, neg_zero])
  let s := univ.filter (fun S : Finset (Fin d) => k ≤ S.card)
  have hall (S : Finset (Fin d)) : ∃ r : ℝ → ℝ, Continuous r ∧ (S ∈ s → ∀ h : ℝ, h ≠ 0 →
      sampleValue y f h S.card ^ 2 - 2 * f S.card * sampleValue y f h S.card =
        h^2 * (if S.card = k+1 then ∑ j, y j ^ 2 else 0) + h^4 * r h) := by
    by_cases h : S ∈ s
    · obtain ⟨r,hr,he⟩ := sampleValue_fourth hk hi hy hf hs ha hz hz' (mem_filter.mp h).2
      exact ⟨r,hr,fun _ => he⟩
    exact ⟨fun _ => 0,continuous_const,fun he => (h he).elim⟩
  choose r hr he using hall
  refine ⟨fun h => ∑ S ∈ s, r S h, by fun_prop, fun h hh => ?_⟩
  have hsum : (∑ S ∈ s, if S.card = k+1 then ∑ j, y j ^ 2 else 0) =
      ↑(d.choose (k+1)) * ∑ j, y j ^ 2 := by
    rw [← gap_sum_choose, show s = _ from rfl, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S.card = k+1
    · simp [hS]
    · simp [hS]
  rw [gapError_expansion (by omega) (by omega) hc u, hz]
  simp only [u, sampleCoord hc, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  rw [sum_eq_zero (s := univ.filter (fun S : Finset (Fin d) => S.card < k)) (by
      intro S hS
      rw [sampleValue_low hi _ hh (mem_filter.mp hS).2, sub_self, zero_pow (by decide)]),
    zero_add, ← hsum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun S hS => he S hS h hh

/-- Any step asymptotic to a scale tending to zero gives the same leading
excess. This limit for fixed nodes imposes no cap on the coefficients. -/
theorem samplePower_limit_of_ratio {ι : Type*} {l : Filter ι} {h t : ι → ℝ}
    (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) (hi : Function.Injective y)
    (hy : ∑ j, y j = 0) {z : Circle} (hz : gapPhase c (fun _ : Fin d => z) k = 0)
    (ht : Tendsto t l (𝓝 0)) (hrel : Tendsto (fun i => h i / t i) l (𝓝 1)) :
    Tendsto (fun i => gapError c k (samplePower d c z y
      (gapPhase c (fun _ : Fin d => z)) (h i)) / t i ^ 2)
      l (𝓝 (↑(d.choose (k+1)) * ∑ j, y j ^ 2)) := by
  obtain ⟨r, hr, he⟩ := samplePower_fourth hk hkd hc hi hy hz
  have hne := hrel.eventually_ne one_ne_zero
  have hh : Tendsto h l (𝓝 0) := by
    have hs := hrel.mul ht
    rw [mul_zero] at hs
    apply hs.congr'
    filter_upwards [hne] with i hi'
    exact div_mul_cancel₀ _ (show t i ≠ 0 from fun e => hi' (by rw [e, div_zero]))
  let C := ↑(d.choose (k+1)) * ∑ j, y j ^ 2
  have hs := (hrel.pow 2).mul (tendsto_const_nhds (x := C) |>.add
    ((hh.pow 2).mul ((hr.tendsto 0).comp hh)))
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, one_pow, one_mul] at hs
  apply hs.congr'
  filter_upwards [hne] with i hi'
  dsimp only [Function.comp_apply, C]
  rw [he _ (show h i ≠ 0 from fun e => hi' (by rw [e, zero_div])), div_pow]
  ring

/-- In particular the step may depend arbitrarily on the cap A, provided
its ratio to the natural scale tends to one. -/
theorem samplePower_limit_path (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hi : Function.Injective y) (hy : ∑ j, y j = 0)
    {z : Circle} (hz : gapPhase c (fun _ : Fin d => z) k = 0)
    {h : ℝ → ℝ} (hrel : Tendsto (fun A => h A / gapScale k A) atTop (𝓝 1)) :
    Tendsto (fun A => gapError c k (samplePower d c z y
      (gapPhase c (fun _ : Fin d => z)) (h A)) / gapScale k A ^ 2)
      atTop (𝓝 (↑(d.choose (k+1)) * ∑ j, y j ^ 2)) :=
  samplePower_limit_of_ratio hk hkd hc hi hy hz (gapScale_tendsto hk) hrel

/-- A fixed coefficient of t² in the step multiplier leaves enough slack. -/
theorem scaledWeight_cap_quadratic (hk : 2 ≤ k) (hy : ∀ j, 1 ≤ |nodeDen y j|)
    (hf : f (k-2) = 0) (hs : f (k-1)^2 = 1) (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ A in atTop, ∀ j, let t := gapScale k A
      let h := t * (1 + B * t^2)
      |scaledWeight y f h j / h ^ (k-1) * Real.sqrt (1+(h*y j)^2) ^ d| ≤ A := by
  choose p hp he using fun j => scaledWeight_square hk (node_injective hy) hf j d
  let B := 1 + ∑ j, |p j 0|
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨B, hB, ?_⟩
  rw [eventually_all]
  intro j
  have hj : p j 0 < B := by
    have := single_le_sum (f := fun i => |p i 0|) (fun _ _ => abs_nonneg _) (mem_univ j)
    exact lt_of_le_of_lt ((le_abs_self _).trans this) (lt_add_of_pos_left _ zero_lt_one)
  have hl : (f (k-1) * (nodeDen y j)⁻¹)^2 ≤ 1 := by
    rw [mul_pow, hs, one_mul, inv_pow, ← sq_abs]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (hy j))
  let g (t : ℝ) := (1+B*t^2)^2 * p j (t * (1+B*t^2))
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : g 0 < B := by simpa [g] using hj
  filter_upwards [eventually_gt_atTop 0,
    ((hg.tendsto 0).comp (gapScale_tendsto hk)).eventually_lt_const hg0] with A hA hsmall
  let t := gapScale k A
  let h := t * (1 + B*t^2)
  have ht : 0 < t := gapScale_pos k hA
  have hh : 0 < h := by unfold h; positivity
  have ha : A * h ^ (k-1) = (1+B*t^2) ^ (k-1) := by
    rw [show h = _ from rfl, mul_pow, ← mul_assoc, show t = _ from rfl,
      gapScale_pow hk hA, mul_inv_cancel₀ hA.ne', one_mul]
  change |scaledWeight y f h j / h ^ (k-1) * Real.sqrt (1+(h*y j)^2) ^ d| ≤ A
  rw [div_mul_eq_mul_div, abs_div, abs_of_pos (pow_pos hh _), div_le_iff₀ (pow_pos hh _), ha]
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [he, ← pow_mul]
  have hlt : h ^ 2 * p j h ≤ B * t ^ 2 := by
    change (1+B*t^2)^2 * p j h < B at hsmall
    rw [show h^2 = t^2 * (1+B*t^2)^2 by unfold h; rw [mul_pow], mul_assoc]
    conv_rhs => rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsmall.le (sq_nonneg _)
  calc
    _ ≤ 1+B*t^2 := add_le_add hl hlt
    _ = (1+B*t^2)^1 := by rw [pow_one]
    _ ≤ (1+B*t^2)^((k-1)*2) := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)

/-- The normalized excess of the constructed powers has a continuous
fourth-order remainder. The corresponding estimate for the minima is
one-sided and its constants need not be uniform in the format. -/
theorem gap_upper_rate (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ A in atTop, gap d k c A ≤ symGap d k c A ∧
      symGap d k c A ≤ gapScale k A ^ 2 * (↑(d.choose (k+1)) * V k) + D * gapScale k A ^ 4 := by
  obtain ⟨z, hz⟩ := sample_phase (show 0 < d by omega) hc k
  obtain ⟨hf, hs, _⟩ := sample_phase_values hk hc _ hz
  obtain ⟨B, hB, hcap⟩ := scaledWeight_cap_quadratic hk (optNodes_den hk) hf hs d
  obtain ⟨r, hr, he⟩ := samplePower_fourth hk hkd hc
    (node_injective (optNodes_den hk)) (optNodes_center hk) hz
  let C := (d.choose (k+1) : ℝ) * V k
  let g (t : ℝ) := (2*B + B^2*t^2)*C + (1+B*t^2)^4 * r (t * (1+B*t^2))
  have hg : Continuous g := by unfold g; fun_prop
  let D := |g 0| + 1
  have hg0 : g 0 < D := (le_abs_self _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨D, by unfold D; positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hcap,
    ((hg.tendsto 0).comp (gapScale_tendsto hk)).eventually_lt_const hg0] with A hA hcA hD
  let t := gapScale k A
  let h := t * (1+B*t^2)
  have ht : 0 < t := gapScale_pos k hA
  have hh : 0 < h := by unfold h; positivity
  refine ⟨gap_le_symGap _ _ _ hA.le, (samplePower_cap d c z hA.le hcA).trans ?_⟩
  rw [he h hh.ne']
  change h^2*C + h^4*r h ≤ t^2*C + D*t^4
  calc
    _ = t^2*C + g t * t^4 := by unfold g h; ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (show g t < D from hD).le (by positivity)) _

end FlatteningBorderRank.RealExample
end
end
