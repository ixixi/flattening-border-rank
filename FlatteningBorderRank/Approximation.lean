module

public import FlatteningBorderRank.Binary
public import SimApprox.Main

/-! # Product counts for a common approximation supplied by SimApprox -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

/-- The rank guarantees describe the *same* tensor Y as the error estimate.
For real inputs only the border guarantee uses the complex embedding. -/
def ApproximationClaim {𝕂 : Type} [RCLike 𝕂] (φ : 𝕂 →+* ℂ) (r N : ℕ) (C : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ (X : Arr 𝕂 m), sqF X = 1 → ∀ (η : ℝ), 0 ≤ η → Cutwise r X η →
      ∃ Y : Arr 𝕂 m, AllCuts r Y ∧
        (sqF (X - Y)) ^ N ≤ C * (d : ℝ) ^ N * η ∧
        BorderRankLE (m := m) (K r) (fun a => φ (Y a)) ∧ RankLE (d * K r) Y ∧
        ((∀ i, m i ≤ 2) → BorderRankLE (m := m) (binaryK r) (fun a => φ (Y a)) ∧
          RankLE (d * binaryK r) Y) ∧
        BorderRankLE (m := m) (H r) (fun a => φ (Y a)) ∧ RankLE (d * H r) Y

/-- Apply the exact theorems to the common witness of SimApprox, with its
original constants shared by the two scalar fields. -/
theorem simultaneous_product_bounds (r : ℕ) (hr : 1 ≤ r) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 < C ∧
      ApproximationClaim Complex.ofRealHom r N C ∧
      ApproximationClaim (RingHom.id ℂ) r N C := by
  obtain ⟨N, C, hp, hc, hR, hC⟩ := SimApprox.main_real_complex r hr
  refine ⟨N, C, hp, hc, ?_, ?_⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Y, hy, he⟩ := hR d hd m hm X hx η hη h
    have hd' : 0 < d := by omega
    exact ⟨Y, hy, he, border_complexified hr hd' hy, ordinary_real hr hd' hy,
      fun hb => binary_real hr hd' hb hy, real_H hr hd' hy⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Y, hy, he⟩ := hC d hd m hm X hx η hη h
    have hd' : 0 < d := by omega
    exact ⟨Y, hy, he, border_complex hr hd' hy, ordinary_complex hr hd' hy,
      fun hb => binary_complex hr hd' hb hy, complex_H hr hd' hy⟩

end FlatteningBorderRank
end
end
