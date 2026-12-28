module

public import FlatteningBorderRank.Algebra.Expansion
public import FlatteningBorderRank.Interpolation.Lifting

/-! # Product formulas for the two rank bounds -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open Filter Topology SimApprox Module

variable {d k r : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [Field 𝕂]

namespace SpectralData

variable {B : Fin (k-1) → Ops r} (D : SpectralData B)

theorem total_eq : ∑ h, D.s h = r := by simpa using D.total

theorem size_le (h : D.I) : D.s h ≤ r :=
  (Finset.single_le_sum (f := D.s) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ h)).trans_eq D.total_eq

theorem card_le : Fintype.card D.I ≤ r := by
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun h _ =>
    (show 1 ≤ D.s h from D.pos h)).trans_eq D.total_eq

end SpectralData

namespace Presentation

variable (φ : 𝕂 →+* ℂ) {X : Arr 𝕂 m} (p : Presentation r X k)
  {s : ℕ} (g : Grid k s true)

def constantTerm (lam : Fin (k - 1) → ℂ) (i : Fin d) (b : Fin (m i)) :=
  φ (p.c0 i b) + ∑ j, φ (p.c i b j) * lam j

def linearTerm (x : Fin (k - 1) → ℝ) (i : Fin d) (b : Fin (m i)) :=
  ∑ j, φ (p.c i b j) * x j

open Polynomial in
theorem line_product (a : FullIdx m) (lam : Fin (k - 1) → ℂ) (u : g.U) :
    line (r := k) (g.ξ u) (p.product φ lam a) =
    ∏ i ∈ p.Kᶜ, (C (p.constantTerm φ lam i (a i)) +
      C (p.linearTerm φ (g.ξ u) i (a i)) * Polynomial.X) := by
  rw [product, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [affine, constantTerm, linearTerm, line, map_add, map_smul, map_one,
    map_sum, MvPolynomial.aeval_X, smul_eq_C_mul, mul_one, map_mul, mul_add, mul_assoc,
    Finset.sum_add_distrib, Finset.sum_mul, add_assoc]

variable {Y : Arr ℂ m} (q : Presentation r Y k)
  (E : SpectralData (q.generators (RingHom.id ℂ))) (gr : ∀ i, Grid k (E.s i))

def approx (t : ℂ) (a : FullIdx m) : ℂ :=
  ∑ j : Σ i, (gr i).U, (q.jet (RingHom.id ℂ) E (fun i => a i.val) j.1).weight (gr j.1) t j.2 *
    ∏ i ∈ q.Kᶜ, MvPolynomial.eval (fun k => t * (gr j.1).ξ j.2 k)
      (q.affine (RingHom.id ℂ) (E.lam j.1) i (a i))

theorem approx_tendsto (a : FullIdx m) :
    Tendsto (fun t => q.approx E gr t a) (𝓝[≠] (0 : ℂ)) (𝓝 (Y a)) := by
  have he : Y a = _ := q.expansion (RingHom.id ℂ) E a
  rw [he]
  have hh := tendsto_finsetSum Finset.univ fun h _ =>
    (q.jet (RingHom.id ℂ) E (fun i => a i.val) h).limit (gr h)
      (q.product (RingHom.id ℂ) (E.lam h) a)
  apply hh.congr'
  exact Eventually.of_forall fun t => by simp only [approx, Fintype.sum_sigma, product, map_prod]

theorem approx_error :
    Tendsto (fun t => sqF (Y - q.approx E gr t)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun a _ =>
    ((tendsto_const_nhds (x := Y a)).sub (q.approx_tendsto E gr a)).norm.pow 2
  simpa [sqF] using h

end Presentation
end FlatteningBorderRank
end
end
