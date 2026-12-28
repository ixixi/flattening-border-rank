module

public import FlatteningBorderRank.Algebra.CapReference

/-! # Persistence of the sign stabilizer under perturbation -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ}

/-- Successive doubling cannot keep a nonidentity power in the
half-unit disk around 1. -/
theorem capPowerAway {z : ℂ} (hz : z ≠ 1) : ∃ m : ℕ, 1/2 ≤ ‖z^m - 1‖ := by
  by_contra! h
  let r := ‖z-1‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hh (m : ℕ) : (3/2:ℝ) * ‖z^m - 1‖ ≤ ‖z^(m*2) - 1‖ := by
    have h1 : (2:ℝ) ≤ ‖z^m + 1‖ + ‖z^m - 1‖ := by
      have he := norm_sub_le (z^m + 1) (z^m - 1)
      rw [show z^m + 1 - (z^m - 1) = 2 by ring] at he
      simpa using he
    have h2 : (3/2:ℝ) ≤ ‖z^m + 1‖ := by linarith only [h m, h1]
    rw [pow_mul, show (z^m)^2 - 1 = (z^m + 1) * (z^m - 1) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hb (n : ℕ) : (1 + (n:ℝ)/2) * r ≤ ‖z^(2^n) - 1‖ := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      refine le_trans ?_ (hh _)
      linarith only [hr, mul_nonneg (Nat.cast_nonneg n) hr.le, ih]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
  have ht := (div_lt_iff₀ hr).mp hn
  linarith only [ht, hr, hb n, h (2^n)]

/-- Given a nontrivial stabilizer modulo signs, a power stays a fixed
distance away from the sign subgroup. -/
theorem capPower_stabilizer {q : Fin d → Circle} {Y : Arr ℝ (format d)}
    (hq : ∏ i, q i = 1) (he : capRotate q Y = Y) {i : Fin d} (hi : q i ^ 2 ≠ 1) :
    ∃ u : Fin d → Circle, (∏ i, u i) = 1 ∧ capRotate u Y = Y ∧
      1/2 ≤ ‖(u i : ℂ)^2 - 1‖ := by
  have hn : (q i : ℂ)^2 ≠ 1 := by
    rw [← Circle.coe_pow, ← Circle.coe_one]
    exact fun h => hi (Circle.ext h)
  obtain ⟨m,hm⟩ := capPowerAway hn
  refine ⟨q^m,?_,?_,?_⟩
  · simp only [Pi.pow_apply, prod_pow, hq, one_pow]
  · clear hm
    induction m with
    | zero => rw [pow_zero, capRotate_one]
    | succ m ih =>
      rw [pow_succ, capRotate_mul, he]
      exact ih
  · rw [Pi.pow_apply, Circle.coe_pow, ← pow_mul, mul_comm m, pow_mul]
    exact hm

theorem capRotate_trunc_stabilizer (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    {u : Fin d → Circle} (hu : admissible c k u)
    {q : Fin d → Circle} (hq : ∏ i, q i = 1)
    (he : capRotate q (trunc (fun i => u i) c k) = trunc (fun i => u i) c k) (i : Fin d) :
    q i ^ 2 = 1 := by
  rw [capRotate_trunc hq] at he
  have h := (trunc_eq_iff hc (by omega) hkd (t := fun i => q i * u i) hu).mp he.symm i
  rw [Circle.coe_mul, mul_pow] at h
  apply Circle.ext
  rw [Circle.coe_pow, Circle.coe_one]
  exact mul_right_cancel₀ (pow_ne_zero _ (u i).coe_ne_zero)
    (h.symm.trans (one_mul _).symm)

/-- If a tensor has just the sign stabilizer, the same holds throughout
a neighborhood. Compactness applies after the powering step. -/
theorem capRotate_stable {Y : Arr ℝ (format d)}
    (hY : ∀ q : Fin d → Circle, (∏ i, q i) = 1 → capRotate q Y = Y → ∀ i, q i ^ 2 = 1) :
    ∀ᶠ Z in 𝓝 Y, ∀ q : Fin d → Circle, (∏ i, q i) = 1 →
      capRotate q Z = Z → ∀ i, q i ^ 2 = 1 := by
  have hh (i : Fin d) : ∀ᶠ Z in 𝓝 Y, ∀ q : Fin d → Circle, (∏ i, q i) = 1 →
      capRotate q Z = Z → q i ^ 2 = 1 := by
    by_contra h
    let S := {Z | ¬ ∀ q : Fin d → Circle, (∏ i, q i) = 1 → capRotate q Z = Z → q i ^ 2 = 1}
    let l := 𝓝 Y ⊓ 𝓟 S
    have hn : l.NeBot := frequently_iff_neBot.mp (not_eventually.mp h)
    have hs : ∀ᶠ Z in l, Z ∈ S :=
      (eventually_principal.mpr fun _ h' => h').filter_mono inf_le_right
    have hbad Z (hZ : Z ∈ S) : ∃ q : Fin d → Circle, (∏ j, q j) = 1 ∧ capRotate q Z = Z ∧
        1/2 ≤ ‖(q i : ℂ)^2 - 1‖ := by
      simp only [S, Set.mem_ofPred_eq, not_forall, exists_prop] at hZ
      obtain ⟨q,hq,he,hi⟩ := hZ
      exact capPower_stabilizer hq he hi
    choose! q hq he hi using hbad
    obtain ⟨Q,_,hQ⟩ := (isCompact_univ (X := Fin d → Circle)).exists_mapClusterPt
      (show map q l ≤ 𝓟 Set.univ by simp)
    obtain ⟨f,hfl,hf⟩ := mapClusterPt_iff_ultrafilter.mp hQ
    have hfY : Tendsto id (f : Filter _) (𝓝 Y) := tendsto_id.mono_left (hfl.trans inf_le_left)
    have hp : Continuous (fun p : Fin d → Circle => ∏ i, p i) := by fun_prop
    have hp' : ∏ i, Q i = 1 := tendsto_nhds_unique_of_eventuallyEq
      ((hp.tendsto _).comp hf) tendsto_const_nhds ((hs.filter_mono hfl).mono hq)
    have hr := (capRotate_continuous.tendsto _).comp (hf.prodMk_nhds hfY)
    have he' : capRotate Q Y = Y :=
      tendsto_nhds_unique_of_eventuallyEq hr hfY ((hs.filter_mono hfl).mono he)
    have hcont : Continuous (fun p : Fin d → Circle => ‖(p i : ℂ)^2 - 1‖) :=
      (((circle_coe_cont.comp (continuous_apply i)).pow _).sub continuous_const).norm
    have hle : 1/2 ≤ ‖(Q i : ℂ)^2 - 1‖ :=
      ge_of_tendsto ((hcont.tendsto _).comp hf) ((hs.filter_mono hfl).mono hi)
    rw [← Circle.coe_pow, hY Q hp' he' i, Circle.coe_one, sub_self, norm_zero] at hle
    norm_num at hle
  filter_upwards [eventually_all.mpr hh] with Z hn q hq he i
  exact hn i q hq he

theorem CapBranch.stabilizer (B : CapBranch d k) (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    {z : Circle} (hz : gapPhase c (fun _ : Fin d => z) (k-1) = 1) :
    ∀ᶠ A in atTop, ∀ q : Fin d → Circle, (∏ i, q i) = 1 →
      (capRotate q (B.reference c A z) = B.reference c A z ↔ ∀ i, q i ^ 2 = 1) := by
  have ha : admissible c k (fun _ : Fin d => z) := by
    have he := gapPhase_pair hc (fun _ : Fin d => z) (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), hz] at he
    have hz' : gapPhase c (fun _ : Fin d => z) k = 0 := by nlinarith
    exact (div_eq_zero_iff.mp hz').resolve_right (norm_ne_zero_iff.mpr hc)
  have ht := capRotate_stable (fun _ hq he => capRotate_trunc_stabilizer hk hkd hc ha hq he)
  filter_upwards [(B.reference_limit hk hkd hc hz).eventually ht] with A h q hq
  exact ⟨h q hq,fun hs => capRotate_sign hq hs _⟩

end FlatteningBorderRank.RealExample
end
end
