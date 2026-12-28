module

public import FlatteningBorderRank.Algebra.CapPermutations
public import FlatteningBorderRank.Algebra.CapUniform

/-! # One threshold for all amplitudes and the complete minimizing orbit -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ}

/-- For a common sufficiently large cap and any choice of the common
frame of positive phase, the analytic branch is an orbit representative. -/
theorem CapBranch.model_uniform (B : CapBranch d k) (hk : 2 ≤ k) (hkd : k < d) :
    ∀ᶠ A in atTop, ∀ (c : ℂ), c ≠ 0 → ∀ (z : Circle),
      gapPhase c (fun _ : Fin d => z) (k-1) = 1 →
      let t := gapScale k A
      let X := B.X (t^2)
      CapModel c A d (capSigned d c A t (capWeight k t X) X.1) (fun j => z * capRay (t*X.1 j)) := by
  filter_upwards [eventually_gt_atTop 0,B.stabilizer_uniform hk hkd,B.aligned_uniform hk hkd]
    with A hA hs ha c hc z hz
  exact B.model_of_aligned hc hA hz (hs c hc z) (ha c hc)

/-- Signed powers representing the common orbit, and both directions
of the classification of all minimizing representations. -/
theorem capModel_uniform (hk : 2 ≤ k) (hkd : k < d) :
    ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 →
      ∃ (r : Fin k → ℝ) (z : Fin k → Circle), CapModel c A d r z ∧
      ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      ((∀ j, |w j| ≤ A * ‖c‖) ∧ gapError c k (weightedSum w v) = gap d k c A) ↔
        ∃ q : Fin d → Circle, (∏ i, q i) = 1 ∧ CapEquivalent w v r (fun j i => q i * z j) := by
  obtain ⟨B⟩ := capBranch hk hkd
  filter_upwards [B.model_uniform hk hkd] with A h c hc
  obtain ⟨z,hz,_⟩ := capFrame (d := d) (k := k) (by omega) (by omega) hc
    (show |(0:ℝ)| ≤ 1 by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,Real.sqrt_one] at hz
  have hm := h c hc z hz
  exact ⟨_,_,hm,hm.representations⟩

/-- Uniform classification, including the uniqueness of each feasible
k-term representation of a given minimizing tensor. The cap is imposed
on both representations. -/
theorem capClassification (hk : 2 ≤ k) (hkd : k < d) :
    ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 →
      Nonempty ((Fin (d-1) → Circle) ≃ₜ {Y : Arr ℝ (format d) // CapMinimum c k A Y}) ∧
      Nat.card {Y : Arr ℝ (format d) // CapMinimum c k A Y ∧ Symmetric Y} = d ∧
      ∀ (w w' : Fin k → ℝ) (v v' : Fin k → Fin d → Circle),
        (∀ j, |w j| ≤ A * ‖c‖) → (∀ j, |w' j| ≤ A * ‖c‖) →
        gapError c k (weightedSum w v) = gap d k c A →
        (weightedSum w v = weightedSum w' v' ↔ CapEquivalent w v w' v') := by
  filter_upwards [capModel_uniform hk hkd] with A h c hc
  obtain ⟨r,z,hm,_⟩ := h c hc
  have hh := hm.classification (by omega)
  exact ⟨hh.1,hh.2,fun _ _ _ _ hw hw' he => ⟨hm.unique hw hw' he,CapEquivalent.sum⟩⟩

end FlatteningBorderRank.RealExample
end
end
