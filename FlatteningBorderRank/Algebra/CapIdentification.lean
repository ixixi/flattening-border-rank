module

public import FlatteningBorderRank.Algebra.CapMovingPowers
public import FlatteningBorderRank.Algebra.CapSmall
public import FlatteningBorderRank.Algebra.CapManyUnique

/-! # Removing the coefficient bound on representations of a fixed minimizer -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ}

/-- The large-cap model supplies nonzero weights and distinct affine
slopes before the common slot rotations. -/
theorem capMinimum_slopes (hk : 2 ≤ k) (hkd : k < d) :
    ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 → ∀ Y : Arr ℝ (format d), CapMinimum c k A Y →
      ∃ (b x : Fin k → ℝ) (q : Fin d → Circle),
        (∀ j, b j ≠ 0) ∧ Function.Injective x ∧
        (∀ j, |capPowWeight d b x j| ≤ A * ‖c‖) ∧
        Y = weightedSum (capPowWeight d b x) (fun j i => q i * capRay (x j)) := by
  obtain ⟨B⟩ := capBranch hk hkd
  filter_upwards [eventually_gt_atTop 0, B.model_uniform hk hkd,
    (gapScale_tendsto hk).eventually (B.injective hk)] with A hA hm hi c hc Y hY
  obtain ⟨z,hz,_⟩ := capFrame (d := d) (k := k) (by omega) (by omega) hc
    (show |(0:ℝ)| ≤ 1 by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,Real.sqrt_one] at hz
  let t := gapScale k A
  let X := B.X (t^2)
  let b (j : Fin k) := A * ‖c‖ * capWeight k t X j
  let x (j : Fin k) := t * X.1 j
  have h : CapModel c A d (capPowWeight d b x) (fun j => z * capRay (x j)) := hm c hc z hz
  obtain ⟨q,_,he⟩ := (h.tensors Y).mp hY
  refine ⟨b,x,fun i => q i * z,?_,?_,h.bound,?_⟩
  · intro j hbj
    have hl := gap_weight_lower hkd.le hc h.bound h.minimum.2 j
    rw [capPowWeight,hbj,zero_mul,abs_zero] at hl
    exact (mul_pos (lt_min hA zero_lt_one) (norm_pos_iff.mpr hc)).not_ge hl
  · exact fun _ _ heq => hi (mul_left_cancel₀ (gapScale_pos k hA).ne' heq)
  · simpa only [capRotate_weighted, mul_assoc] using he

/-- A fixed minimizing tensor has an interval of inequivalent representations
under any relaxation of the cap. Only the central one obeys the original cap. -/
theorem capMinimum_many (hk : 2 ≤ k) (hkd : k < d) (hdk : d+1 < 2*k) :
    ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 → ∀ Y : Arr ℝ (format d), CapMinimum c k A Y →
      ∀ M, A * ‖c‖ < M →
      ∃ (w : ℝ → Fin k → ℝ) (v : ℝ → Fin k → Fin d → Circle) (δ : ℝ),
        0 < δ ∧ (Set.Ioo 0 δ).Infinite ∧ ContinuousAt w 0 ∧ ContinuousAt v 0 ∧ (∀ j, |w 0 j| ≤ A * ‖c‖) ∧
        ∀ t : ℝ, |t| < δ →
          (∀ j, w t j ≠ 0 ∧ |w t j| < M) ∧ weightedSum (w t) (v t) = Y ∧
          (t ≠ 0 → ∃ j, A * ‖c‖ < |w t j|) ∧
          ∀ s : ℝ, |s| < δ → CapEquivalent (w s) (v s) (w t) (v t) → s = t := by
  filter_upwards [capMinimum_slopes hk hkd,capClassification hk hkd]
    with A hs hu c hc Y hY M hM
  obtain ⟨b,x,q,hb,hx,hA,he⟩ := hs c hc Y hY
  obtain ⟨y,w,δ,hδ,hy,_,hw,hw₀,ht⟩ :=
    capMovingPowers (by omega) (by omega) hdk hb hx q (fun j => (hA j).trans_lt hM)
  let v (t : ℝ) (j : Fin k) (i : Fin d) := q i * capRay (y t j)
  have h₀ : ∀ j, |w 0 j| ≤ A * ‖c‖ := by rwa [hw₀]
  have hd : |(0:ℝ)| < δ := by rwa [abs_zero]
  refine ⟨w,v,δ,hδ,Set.Ioo_infinite hδ,hw,capMovingFactors hy,h₀,fun t h => ?_⟩
  obtain ⟨hb',_,he',hu'⟩ := ht t h
  refine ⟨hb',he'.trans he.symm,?_,hu'⟩
  intro hn
  by_contra! hA'
  obtain ⟨_,_,he₀,_⟩ := ht 0 hd
  have hc₀ := (hu c hc).2.2 (w 0) (w t) (v 0) (v t) h₀ hA'
    (by rw [show weightedSum (w 0) (v 0) = Y from he₀.trans he.symm]; exact hY.2)
  exact hn (hu' 0 hd (hc₀.mp (he₀.trans he'.symm))).symm

/-- Neither of the two competing representations is subject to a bound. -/
theorem capMinimum_unique (hk : 2 ≤ k) (hkd : k < d) (hdk : 2*k ≤ d+1) :
    ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 →
      ∀ (w w' : Fin k → ℝ) (v v' : Fin k → Fin d → Circle),
        CapMinimum c k A (weightedSum w v) →
        (weightedSum w v = weightedSum w' v' ↔ CapEquivalent w v w' v') := by
  filter_upwards [capMinimum_slopes hk hkd] with A hs c hc w w' v v' hm
  obtain ⟨b,x,q,hb,hx,_,he⟩ := hs c hc _ hm
  have hw (j) : capPowWeight d b x j ≠ 0 :=
    mul_ne_zero (hb j) (pow_ne_zero d (by positivity))
  have hv (i) : Function.Injective (fun j => (q i * capRay (x j))^2) :=
    (capRay_square (q i)).comp hx
  exact ⟨fun e => (manyUnique (by omega) hdk hw (v := fun j i => q i * capRay (x j))
    hv he.symm).symm.trans (manyUnique (by omega) hdk hw hv (he.symm.trans e)),CapEquivalent.sum⟩

end FlatteningBorderRank.RealExample
end
end
