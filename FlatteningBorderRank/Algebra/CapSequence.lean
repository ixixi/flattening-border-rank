module

public import FlatteningBorderRank.Algebra.CapSymmetry

/-! # A single aligned subsequence with all four profile limits -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology

/-- The sequential form of `capProfile`. One fixed permutation suffices, and
every index of the selected subsequence admits the aligned representation. -/
theorem capProfile_subseq {d k : ℕ} {c : ℂ} {A : ℕ → ℝ}
    {w : ℕ → Fin k → ℝ} {v : ℕ → Fin k → Fin d → Circle}
    (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) (hA : Tendsto A atTop atTop)
    (hw : ∀ᶠ n in atTop, ∀ j, |w n j| ≤ A n * ‖c‖)
    (he : ∀ᶠ n in atTop, gapError c k (weightedSum (w n) (v n)) = gap d k c (A n)) :
    ∃ (φ : ℕ → ℕ) (e : Equiv.Perm (Fin k)) (u : ℕ → Fin d → Circle)
      (b x : ℕ → Fin k → ℝ), StrictMono φ ∧
      Tendsto x atTop (𝓝 (optNodes k)) ∧
      Tendsto b atTop (𝓝 (fun j => (nodeDen (optNodes k) j)⁻¹)) ∧
      Tendsto (fun n => gapPhase c (u n) (k-1)) atTop (𝓝 1) ∧
      (∀ S : Finset (Fin d), S.card < k → Tendsto
        (fun n => gapCoord c (u n) (weightedSum (w (φ n)) (v (φ n))) S - gapPhase c (u n) S.card)
        atTop (𝓝 0)) ∧
      ∀ n, CapAligned c (A (φ n)) (gapScale k (A (φ n))) (w (φ n)) (v (φ n)) e (u n) (b n) (x n) := by
  obtain ⟨f,e,u,b,x,hf,_,hx,hb,hp,hr,ha⟩ := capProfile hk hkd hc hA hw he
  let residual (n : ℕ) (S : {S : Finset (Fin d) // S.card < k}) :=
    gapCoord c (u n) (weightedSum (w n) (v n)) S.val - gapPhase c (u n) S.val.card
  have hres : Tendsto residual f (𝓝 0) := tendsto_pi_nhds.mpr fun S => hr S.val S.property
  -- The finer filter f need not have a countable basis. Retain just the
  -- index going to infinity and convergence of the finite tuple of data.
  have ht := hx.prodMk_nhds (hb.prodMk_nhds (hp.prodMk_nhds hres))
  obtain ⟨ψ,hψ,hψa⟩ := exists_seq_forall_of_frequently
    (ha.frequently.filter_mono (le_inf hf ht.le_comap))
  obtain ⟨θ,hθ,hφ⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_inf.mp hψ).1
  have h := (tendsto_comap_iff.mp (tendsto_inf.mp hψ).2).comp hθ.tendsto_atTop
  exact ⟨ψ ∘ θ,e,u ∘ ψ ∘ θ,b ∘ ψ ∘ θ,x ∘ ψ ∘ θ,hφ,h.fst_nhds,h.snd_nhds.fst_nhds,
    h.snd_nhds.snd_nhds.fst_nhds,fun S hS => h.snd_nhds.snd_nhds.snd_nhds.apply_nhds ⟨S,hS⟩,
    fun n => hψa (θ n)⟩

end FlatteningBorderRank.RealExample
end
end
