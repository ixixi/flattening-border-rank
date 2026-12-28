module

public import FlatteningBorderRank.Interpolation.Extraction

/-! # Componentwise coefficient representation for commuting products -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox Module

variable {r d k : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [Field 𝕂]

abbrev Square (r : ℕ) (𝕂 : Type) := Matrix (Fin r) (Fin r) 𝕂
abbrev Ops (r : ℕ) := End ℂ (Fin r → ℂ)

variable (φ : 𝕂 →+* ℂ)

/-- Extend a linear functional from the matrix units to the complex matrices. -/
def extendFunctional (f : Square r 𝕂 →ₗ[𝕂] 𝕂) : Square r ℂ →ₗ[ℂ] ℂ :=
  ∑ i, ∑ j, φ (f (Matrix.single i j 1)) • Matrix.entryLinearMap ℂ ℂ i j

theorem extendFunctional_apply (f : Square r 𝕂 →ₗ[𝕂] 𝕂) (A : Square r 𝕂) :
    extendFunctional φ f (φ.mapMatrix A) = φ (f A) := by
  have h : (∑ i, ∑ j, A i j • Matrix.single i j (1 : 𝕂)) = A := by
    ext k l
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  conv_rhs => rw [← h]
  simp only [extendFunctional, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Matrix action on the complexified coordinate space. -/
def action : Square r 𝕂 →+* Ops r :=
  Matrix.toLinAlgEquiv'.toRingHom.comp φ.mapMatrix

theorem action_smul (a : 𝕂) (A : Square r 𝕂) :
    action φ (a • A) = φ a • action φ A := by
  have h : φ.mapMatrix (a • A) = φ a • φ.mapMatrix A := by
    ext i j
    simp [RingHom.mapMatrix_apply]
  change Matrix.toLinAlgEquiv' (φ.mapMatrix (a • A)) = φ a • Matrix.toLinAlgEquiv' _
  rw [h, map_smul]

namespace Presentation
variable {X : Arr 𝕂 m} (p : Presentation r X k)

def generators (j : Fin (k - 1)) := action φ (p.B j)

theorem spectral : Nonempty (SpectralData (p.generators φ)) :=
  spectralData _ (fun i j => (p.hB i j).map (action φ))

def affine (lam : Fin (k - 1) → ℂ) (i : Fin d) (b : Fin (m i)) : Multi k :=
  φ (p.c0 i b) • 1 + ∑ j, φ (p.c i b j) • (lam j • 1 + MvPolynomial.X j)

def product (lam : Fin (k - 1) → ℂ) (a : FullIdx m) : Multi k :=
  ∏ i ∈ p.Kᶜ, p.affine φ lam i (a i)

variable (D : SpectralData (p.generators φ))

theorem affine_eval (h : D.I) (i : Fin d) (b : Fin (m i)) :
    D.F h (p.affine φ (D.lam h) i b) =
      action φ (p.c0 i b • (1 : Square r 𝕂) + ∑ j, p.c i b j • p.B j) := by
  simp only [affine, map_add, map_smul, map_one, map_sum, D.shift, add_sub_cancel,
    action_smul, generators]

theorem product_eval (h : D.I) (a : FullIdx m) (L : Finset (Fin d)) :
    D.F h (∏ i ∈ L, p.affine φ (D.lam h) i (a i)) =
      action φ (L.noncommProd
        (fun i => p.c0 i (a i) • (1 : Square r 𝕂) + ∑ j, p.c i (a i) j • p.B j)
        (fun _ _ _ _ _ => commute_affine _ p.hB _ _ _ _)) := by
  induction L using Finset.induction_on with
  | empty => erw [Finset.prod_empty, Finset.noncommProd_empty, map_one, map_one]
  | insert i L hi ih =>
    erw [Finset.prod_insert hi, Finset.noncommProd_insert_of_notMem _ _ _ _ hi, map_mul, map_mul,
      p.affine_eval, ih]

def functional (x : Coord m p.K) : Ops r →ₗ[ℂ] ℂ :=
  extendFunctional φ (p.ℓ x) ∘ₗ Matrix.toLinAlgEquiv'.symm.toLinearEquiv.toLinearMap

theorem functional_action (x : Coord m p.K) (A : Square r 𝕂) :
    p.functional φ x (action φ A) = φ (p.ℓ x A) := by
  change extendFunctional φ (p.ℓ x)
    (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' (φ.mapMatrix A))) = _
  rw [AlgEquiv.symm_apply_apply, extendFunctional_apply]

def jet (x : Coord m p.K) (h : D.I) : Jet k (D.s h) where
  L := p.functional φ x ∘ₗ LinearMap.mulRight ℂ (D.P h) ∘ₗ (D.F h).toLinearMap
  vanish α hα := by
    change p.functional φ x (D.F h (MvPolynomial.monomial α 1) * D.P h) = _
    rw [D.vanish h α hα, map_zero]

/-- Every slice is a sum of functionals on products of affine factors.
The factors do not depend on the coordinates on K. -/
theorem expansion (a : FullIdx m) :
    φ (X a) = ∑ h : D.I, (p.jet φ D (fun i => a i.val) h).L
      (p.product φ (D.lam h) a) := by
  let A := (p.Kᶜ : Finset _).noncommProd
        (fun i => p.c0 i (a i) • (1 : Square r 𝕂) + ∑ j, p.c i (a i) j • p.B j)
        (fun _ _ _ _ _ => commute_affine _ p.hB _ _ _ _)
  have hX : X a = p.ℓ (fun i => a i.val) A := p.repr a
  rw [hX, ← p.functional_action]
  change _ = ∑ h : D.I, p.functional φ (fun i => a i.val)
    (D.F h (p.product φ (D.lam h) a) * D.P h)
  simp only [product, p.product_eval, ← map_sum, ← Finset.mul_sum, D.sumP, mul_one]
  rfl

end Presentation
end FlatteningBorderRank
end
end
