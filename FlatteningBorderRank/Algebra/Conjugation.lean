module

public import FlatteningBorderRank.Interpolation.Formulas

/-! # Pairing conjugate components over the reals -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open ComplexConjugate Module SimApprox

variable {d k r s : ℕ} {m : Fin d → ℕ}

private theorem conj_smul_poly (z : ℂ) (p : Multi k) :
    MvPolynomial.map (starRingEnd ℂ) (z • p) = conj z • MvPolynomial.map (starRingEnd ℂ) p := by
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]

/-- Combining one jet with the conjugate of another preserves its cutoff.
This does not require any chosen projections to respect conjugation. -/
def Jet.pair (w v : Jet k s) : Jet k s where
  L := {
    toFun := fun p => w.L p + conj (v.L (MvPolynomial.map (starRingEnd ℂ) p))
    map_add' := by intros; simp [add_add_add_comm]
    map_smul' := by
      intro z p
      rw [map_smul, conj_smul_poly, map_smul]
      simp [mul_add] }
  vanish := by
    intro α hα
    change w.L _ + conj (v.L (MvPolynomial.map (starRingEnd ℂ) _)) = _
    rw [MvPolynomial.map_monomial, map_one (starRingEnd ℂ), w.vanish _ hα, v.vanish _ hα]
    simp

namespace Presentation
variable {X : Arr ℝ m} (p : Presentation r X k)
local notation "ρ" => Complex.ofRealHom

theorem conj_product (lam : Fin (k-1) → ℂ) (a : FullIdx m) :
    MvPolynomial.map (starRingEnd ℂ) (p.product ρ lam a) =
      p.product ρ (fun i => conj (lam i)) a := by
  simp only [product, affine, map_prod, map_add, map_sum, conj_smul_poly, map_one, MvPolynomial.map_X]
  simp

private theorem action_conj (B : Square r ℝ) (v : Fin r → ℂ) :
    action ρ B (fun i => conj (v i)) = fun i => conj (action ρ B v i) := by
  change Matrix.toLinAlgEquiv' (Complex.ofRealHom.mapMatrix B) _ = fun i => conj (Matrix.toLinAlgEquiv' (Complex.ofRealHom.mapMatrix B) v i)
  funext i
  simp [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply]

private theorem conj_eigenspace (B : Square r ℝ) (μ : ℂ) (v : Fin r → ℂ)
    (hv : v ∈ (action ρ B).maxGenEigenspace μ) :
    (fun i => conj (v i)) ∈ (action ρ B).maxGenEigenspace (conj μ) := by
  rw [End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have h : ((action ρ B - conj μ • 1) ^ k) (fun i => conj (v i)) =
      (fun i => conj (((action ρ B - μ • 1) ^ k) v i)) := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
        LinearMap.sub_apply, LinearMap.sub_apply, action_conj]
      funext i
      simp
  rw [h, hk]
  funext i
  simp

def joint (lam : Fin (k-1) → ℂ) : Submodule ℂ (Fin r → ℂ) :=
  ⨅ i, (p.generators ρ i).maxGenEigenspace (lam i)

private theorem conj_dimension_le (lam : Fin (k-1) → ℂ) :
    finrank ℂ (p.joint lam) ≤ finrank ℂ (p.joint (fun i => conj (lam i))) := by
  let A := p.joint lam
  let B := p.joint (fun i => conj (lam i))
  let f : A →+ B := {
    toFun := fun x => ⟨fun i => conj (x.val i),
      (Submodule.mem_iInf _).mpr fun j =>
        conj_eigenspace (p.B j) (lam j) x.val (((Submodule.mem_iInf _).mp x.property) j)⟩
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => (starRingEnd ℂ).injective (congrFun (congrArg Subtype.val h) i))
  have hi := (finBasis ℂ A).linearIndependent.map_of_injective_injectiveₛ
    (starRingEnd ℂ) f (starRingEnd ℂ).injective hf (by intro z v; ext; simp [f])
  simpa using hi.fintype_card_le_finrank

theorem conj_dimension (lam : Fin (k-1) → ℂ) :
    finrank ℂ (p.joint lam) = finrank ℂ (p.joint (fun i => conj (lam i))) := by
  have h := p.conj_dimension_le (fun i => conj (lam i))
  rw [show (fun i => conj (conj (lam i))) = lam from funext fun i => starRingEnd_self_apply (lam i)] at h
  exact (p.conj_dimension_le lam).antisymm h

theorem conjugation (D : SpectralData (p.generators ρ)) :
    ∃ τ : D.I → D.I, Function.Involutive τ ∧
      (∀ h, D.lam (τ h) = fun i => conj (D.lam h i)) ∧ ∀ h, D.s (τ h) = D.s h := by
  have hinv (h : D.I) : D.s h = finrank ℂ (p.joint fun i => conj (D.lam h i)) :=
    (D.dim h).trans (p.conj_dimension (D.lam h))
  have hne (h : D.I) : p.joint (fun i => conj (D.lam h i)) ≠ ⊥ := by
    intro h0
    have ht := hinv h
    rw [h0, finrank_bot] at ht
    exact (D.pos h).ne' ht
  choose τ hτ using fun h => D.full _ (hne h)
  refine ⟨τ, fun h => D.inj ?_, hτ, fun h => ?_⟩
  · simp only [hτ, starRingEnd_self_apply]
  · rw [D.dim, hτ]
    exact (hinv h).symm

end Presentation
end FlatteningBorderRank
end
end
