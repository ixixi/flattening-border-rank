module

public import FlatteningBorderRank.Basic

/-! # Uniform rank bounds in the original range

The four propositions are proved from the sharper bounds in `FlatteningBorderRank.Main`.
-/

@[expose] public section
namespace FlatteningBorderRank
open SimApprox

/-- The complex border rank bound, uniform in the number and sizes of the axes. -/
def ComplexBorderTarget : Prop :=
  ∀ (r d : ℕ), 1 ≤ r → 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ X : Arr ℂ m, AllCuts r X → BorderRankLE (H r) X

/-- For real input, take the closure over complex product tensors. -/
def ComplexifiedRealTarget : Prop :=
  ∀ (r d : ℕ), 1 ≤ r → 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ X : Arr ℝ m, AllCuts r X → BorderRankLE (m := m) (H r) (fun a => (X a : ℂ))

/-- Ordinary rank over the original field, to be treated for both ℝ and ℂ. -/
def OrdinaryTarget (𝕂 : Type) [Field 𝕂] : Prop :=
  ∀ (r d : ℕ), 1 ≤ r → 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ X : Arr 𝕂 m, AllCuts r X → RankLE (d * H r) X

end FlatteningBorderRank
end
