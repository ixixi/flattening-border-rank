module

public import FlatteningBorderRank.Basic

/-! # A commuting presentation after separating the exceptional axes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d r : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [Field 𝕂]

theorem commute_affine {n : ℕ} (B : Fin n → Matrix (Fin r) (Fin r) 𝕂)
    (hB : ∀ i j, Commute (B i) (B j)) (x y : 𝕂) (u v : Fin n → 𝕂) :
    Commute (x • (1 : Matrix (Fin r) (Fin r) 𝕂) + ∑ i, u i • B i)
      (y • (1 : Matrix (Fin r) (Fin r) 𝕂) + ∑ i, v i • B i) := by
  refine Commute.add_left ((Commute.one_left _).smul_left x) ?_
  refine Commute.add_right ((Commute.one_right _).smul_right y) ?_
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    ((hB i j).smul_left (u i)).smul_right (v j)

/-- After compressing local supports, separate a small set of axes K.
Each slice on K is a functional of the product of commuting matrices on the remaining axes.
The scalar direction and k−1 generators suffice, independently of the matrix size r. -/
structure Presentation (r : ℕ) (X : Arr 𝕂 m) (k : ℕ := r) where
  hk : 2 ≤ k
  hr : 2 ≤ r
  K : Finset (Fin d)
  hK : K.Nonempty
  hcard : K.card ≤ 2 * (r - 1) + (r - 1) / 2
  hm : ∀ i, m i ≤ r
  B : Fin (k - 1) → Matrix (Fin r) (Fin r) 𝕂
  hB : ∀ i j, Commute (B i) (B j)
  c0 : ∀ i : Fin d, Fin (m i) → 𝕂
  c : ∀ i : Fin d, Fin (m i) → Fin (k - 1) → 𝕂
  ℓ : Coord m K → Matrix (Fin r) (Fin r) 𝕂 →ₗ[𝕂] 𝕂
  repr : ∀ a : FullIdx m, X a = ℓ (fun i => a i.val)
    (Kᶜ.noncommProd
      (fun i => c0 i (a i) • (1 : Matrix (Fin r) (Fin r) 𝕂) + ∑ j, c i (a i) j • B j)
      (fun _ _ _ _ _ => commute_affine B hB _ _ _ _))

end FlatteningBorderRank
end
end
