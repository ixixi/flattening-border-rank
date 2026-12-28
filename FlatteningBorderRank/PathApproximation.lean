module

public import FlatteningBorderRank.PathRanks
public import FlatteningBorderRank.Approximation
public import FlatteningBorderRank.HalfRank

/-! # All path and interpolation bounds on one common approximant -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank

open SimApprox

/-- After choosing a common approximant on the input supports, use any
singleton cap on either the input or the approximant. -/
def PathApproximationClaim {𝕂 : Type} [RCLike 𝕂] (φ : 𝕂 →+* ℂ)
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
          (2 ≤ l → RankLE (orderK l r d) Y ∧
            (3 ≤ r → RankLE (halfOrderK l r d) Y) ∧
            BorderRankLE (m := m) (pathAtK l r d) (fun a => φ (Y a)) ∧
            BorderRankLE (m := m) (pathK l r) (fun a => φ (Y a)) ∧ RankLE (pathOrderK l r d) Y)

theorem path_simultaneous_product_bounds (r : ℕ) (hr : 2 ≤ r) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 < C ∧
      PathApproximationClaim Complex.ofRealHom r N C ∧
      PathApproximationClaim (RingHom.id ℂ) r N C := by
  obtain ⟨N,C,hN,hC,hR,hℂ⟩ := supported_simultaneous_product_bounds r (by omega)
  refine ⟨N,C,hN,hC,?_,?_⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Y,hY,he,hs,hi,hb,ho,hcap⟩ := hR d hd m hm X hx η hη h
    refine ⟨Y,hY,he,hs,hi,hb,ho,fun l hl hc => ?_⟩
    obtain ⟨hb',ho',ht,hord⟩ := hcap l hl hc
    have hsing := hc.elim (fun hh i => (hi i).trans (hh i)) id
    exact ⟨hb',ho',ht,fun h₂ => ⟨hord h₂,fun h₃ => half_order_real h₃ (by omega) hY h₂ hsing,
      path_real hr (by omega) hY h₂ hsing⟩⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Y,hY,he,hs,hi,hb,ho,hcap⟩ := hℂ d hd m hm X hx η hη h
    refine ⟨Y,hY,he,hs,hi,hb,ho,fun l hl hc => ?_⟩
    obtain ⟨hb',ho',ht,hord⟩ := hcap l hl hc
    have hsing := hc.elim (fun hh i => (hi i).trans (hh i)) id
    exact ⟨hb',ho',ht,fun h₂ => ⟨hord h₂,fun h₃ => half_order_complex h₃ (by omega) hY h₂ hsing,
      path_complex hr (by omega) hY h₂ hsing⟩⟩

end FlatteningBorderRank
end
end
