module

public import FlatteningBorderRank.Algebra.PronyFactors
public import FlatteningBorderRank.Algebra.CapIdentification

/-! # Dimension of the representations near a large-cap minimizer -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d k : ℕ}

/-- The free coordinates are the moments d+1 through 2k-1 in the common
rotated frame. The chart is analytic in affine slope and weight coordinates
and locally exhaustive even among presentations by arbitrary products. -/
theorem capMinimum_dimension (hk : 2 ≤ k) (hkd : k < d) (hdk : d+1 < 2*k) :
    ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 → ∀ Y : Arr ℝ (format d), CapMinimum c k A Y →
      ∃ (q : Fin d → Circle) (p : PronyData k) (g : PronyParam d k → PronyData k),
        pronySum q p = Y ∧ (∀ j, |(pronyRep q p).1 j| ≤ A*‖c‖) ∧
        AnalyticAt ℝ g (pronyTail d p) ∧ g (pronyTail d p) = p ∧
        (∀ᶠ u in 𝓝 p, pronySum q u = Y → g (pronyTail d u) = u) ∧
        (∀ M, A*‖c‖ < M → ∀ᶠ t in 𝓝 (pronyTail d p),
          pronySum q (g t) = Y ∧ pronyTail d (g t) = t ∧
          (∀ j, (pronyRep q (g t)).1 j ≠ 0 ∧ |(pronyRep q (g t)).1 j| < M) ∧
          ((∀ j, |(pronyRep q (g t)).1 j| ≤ A*‖c‖) ↔ t = pronyTail d p) ∧
          ∀ s, pronyTail d (g s) = s →
            CapEquivalent (pronyRep q (g s)).1 (pronyRep q (g s)).2
              (pronyRep q (g t)).1 (pronyRep q (g t)).2 → s = t) ∧
        ∃ f : PronyRep d k → PronyParam d k,
          ContinuousAt f (pronyRep q p) ∧ f (pronyRep q p) = pronyTail d p ∧
          (∀ᶠ t in 𝓝 (pronyTail d p), f (pronyRep q (g t)) = t) ∧
          ∀ᶠ r in 𝓝 (pronyRep q p), weightedSum r.1 r.2 = Y →
            pronyRep q (g (f r)) = r := by
  filter_upwards [capMinimum_slopes hk hkd,capClassification hk hkd]
    with A hs hu c hc Y hY
  obtain ⟨b,x,q,hb,hx,hA,he⟩ := hs c hc Y hY
  let p : PronyData k := (b,x)
  have hp : pronySum q p = Y := he.symm
  have hd : 0 < d := by omega
  obtain ⟨g,ha,hg,ht,hi⟩ := pronyChart (by omega : d < 2*k) q p hb hx
  refine ⟨q,p,g,hp,hA,ha,hg,by rwa [← hp],?_,?_⟩
  · intro M hM
    have hl : Tendsto (pronyRep q ∘ g) (𝓝 (pronyTail d p)) (𝓝 (pronyRep q p)) :=
      by simpa only [Function.comp_apply,hg] using ((pronyRep_cont q).continuousAt.comp_of_eq ha.continuousAt hg).tendsto
    have hw : ∀ᶠ t in 𝓝 (pronyTail d p), ∀ j,
        (pronyRep q (g t)).1 j ≠ 0 ∧ |(pronyRep q (g t)).1 j| < M := by
      apply eventually_all.mpr; intro j
      have hj := hl.fst_nhds.apply_nhds j
      exact (hj.eventually_ne (mul_ne_zero (hb j) (pow_ne_zero d
        (by positivity : √(1+x j^2) ≠ 0)))).and (hj.abs.eventually_lt_const ((hA j).trans_lt hM))
    filter_upwards [hw,ht] with t hwt hh
    refine ⟨hh.1.trans hp,hh.2,hwt,⟨fun hc' => ?_,fun e => by rw [e,hg];exact hA⟩,?_⟩
    · have heq := ((hu c hc).2.2 _ _ _ _ hA hc' (he ▸ hY.2)).mp hh.1.symm
      have h := pronyMap_equiv (p := g t) (u := p) (q := q) hd heq
      rw [← hh.2]
      unfold pronyTail
      rw [h]
    · intro s hs' heq
      have h := pronyMap_equiv (p := g t) (u := g s) (q := q) hd heq
      exact hs'.symm.trans ((show pronyTail d (g s) = pronyTail d (g t) by
        unfold pronyTail;rw [h]).trans hh.2)
  · let i : Fin d := ⟨0,hd⟩
    have hf : Tendsto (pronyBack q i) (𝓝 (pronyRep q p)) (𝓝 p) :=
      by simpa only [pronyBack_rep] using (pronyBack_cont q i p).tendsto
    refine ⟨pronyTail d ∘ pronyBack q i, (pronyTail_analytic d p).continuousAt.comp_of_eq
      (pronyBack_cont q i p) (pronyBack_rep q i p),by simp [pronyBack_rep],?_,?_⟩
    · filter_upwards [ht] with t h
      simp [pronyBack_rep,h.2]
    · filter_upwards [hf.eventually hi,pronyLand hkd q i p hb hx] with r hr he he'
      have hl := he (he'.trans hp.symm)
      have hy : pronySum q (pronyBack q i r) = pronySum q p := by
        change weightedSum (pronyRep q (pronyBack q i r)).1
          (pronyRep q (pronyBack q i r)).2 = _
        rw [hl,he',hp]
      rw [Function.comp_apply,hr hy,hl]

end FlatteningBorderRank.RealExample
