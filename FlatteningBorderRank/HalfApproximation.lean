module

public import FlatteningBorderRank.Approximation
public import FlatteningBorderRank.HalfRank

/-! # The halved ordinary bound on the same common approximant -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank

open SimApprox

/-- After choosing a common approximant on the input supports, use any
singleton cap on either the input or the approximant. -/
def HalfApproximationClaim {𝕂 : Type} [RCLike 𝕂] (φ : 𝕂 →+* ℂ)
    (r N : ℕ) (C : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ (X : Arr 𝕂 m), sqF X = 1 → ∀ (η : ℝ), 0 ≤ η → Cutwise r X η →
      ∃ Y : Arr 𝕂 m, AllCuts r Y ∧
        (sqF (X - Y)) ^ N ≤ C * (d : ℝ) ^ N * η ∧
        (∀ i, LinearMap.range (flat {i} Y).mulVecLin ≤ LinearMap.range (flat {i} X).mulVecLin) ∧
        (∀ i, (flat {i} Y).rank ≤ (flat {i} X).rank) ∧
        BorderRankLE (m := m) (sharpK r) (fun a => φ (Y a)) ∧ RankLE (d * sharpK r) Y ∧
        ∀ l, 1 ≤ l → ((∀ i, (flat {i} X).rank ≤ l) ∨ (∀ i, (flat {i} Y).rank ≤ l)) →
          BorderRankLE (m := m) (localK l r) (fun a => φ (Y a)) ∧
          RankLE (d * localK l r) Y ∧ RankLE (l ^ (d-1)) Y ∧
          (2 ≤ l → RankLE (halfOrderK l r d) Y)

theorem half_simultaneous_product_bounds (r : ℕ) (hr : 3 ≤ r) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 < C ∧
      HalfApproximationClaim Complex.ofRealHom r N C ∧
      HalfApproximationClaim (RingHom.id ℂ) r N C := by
  obtain ⟨N,C,hN,hC,hR,hℂ⟩ := supported_simultaneous_product_bounds r (by omega)
  refine ⟨N,C,hN,hC,?_,?_⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Y,hY,he,hs,hi,hb,ho,hcap⟩ := hR d hd m hm X hx η hη h
    refine ⟨Y,hY,he,hs,hi,hb,ho,fun l hl hc => ?_⟩
    obtain ⟨hb',ho',ht,_⟩ := hcap l hl hc
    have hsing := hc.elim (fun hh i => (hi i).trans (hh i)) id
    exact ⟨hb',ho',ht,fun h₂ => half_order_real hr (by omega) hY h₂ hsing⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Y,hY,he,hs,hi,hb,ho,hcap⟩ := hℂ d hd m hm X hx η hη h
    refine ⟨Y,hY,he,hs,hi,hb,ho,fun l hl hc => ?_⟩
    obtain ⟨hb',ho',ht,_⟩ := hcap l hl hc
    have hsing := hc.elim (fun hh i => (hi i).trans (hh i)) id
    exact ⟨hb',ho',ht,fun h₂ => half_order_complex hr (by omega) hY h₂ hsing⟩

end FlatteningBorderRank
end
end
