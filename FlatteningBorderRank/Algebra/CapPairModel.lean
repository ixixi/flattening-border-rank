module

public import FlatteningBorderRank.Algebra.CapPairSigns
public import FlatteningBorderRank.Algebra.CapPairStable
public import FlatteningBorderRank.Algebra.CapPairUnique

/-! # All minimizing decompositions and tensors at every positive two-term cap -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Real SimApprox

variable {d : ℕ} {θ A : ℝ} {c : ℂ}

theorem pairPhase_ne (hd : 3 ≤ d) (hc : c ≠ 0) (hθ : 0 < θ) (hp : d*θ < π) :
    c * (1-(Circle.exp θ : ℂ)^d) ≠ 0 := by
  refine mul_ne_zero hc (sub_ne_zero.mpr ?_)
  intro h
  rw [← Circle.coe_pow,← Circle.exp_natCast_mul,Circle.coe_exp] at h
  have hi := congrArg Complex.im h
  rw [Complex.exp_ofReal_mul_I_im,Complex.one_im] at hi
  exact (sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast (show 0 < d by omega)) hθ) hp).ne hi

/-- The correlation condition fixes the product of the first phases. -/
theorem pairFrame (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A)
    (hθ : 0 < θ) (hp : d*θ < π) (hθg : pairGap d A θ = gap d 2 c A)
    (w : Fin 2 → ℝ) (v : Fin 2 → Fin d → Circle) (hw : ∀ j, |w j| ≤ A*‖c‖)
    (he : gapError c 2 (weightedSum w v) = gap d 2 c A) :
    let a := A*‖c‖
    let C := c * (1-(Circle.exp θ : ℂ)^d)
    ∃ p : Fin d → Circle,
      CapEquivalent w v ![a,-a] ![p,fun i => Circle.exp θ*p i] ∧
      C * (∏ i, (p i : ℂ)) = ↑‖C‖ := by
  intro a C
  have ha : 0 < a := mul_pos hA (norm_pos_iff.mpr hc)
  obtain ⟨p,hv,h⟩ := pairAligned hd hc hA hθ hp hθg w v hw he
  refine ⟨p,hv,?_⟩
  let D := ‖c‖ * √(pairPhase d a a θ)
  have hn : 0 ≤ D := by unfold D; positivity
  have h' : (a:ℂ)*(C * ∏ i, (p i : ℂ)) = ↑D := by
    rw [show D = _ from rfl]
    refine Eq.trans ?_ h
    unfold a C
    ring
  have heq := congrArg norm h'
  rw [norm_mul,norm_mul,norm_prod,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hn] at heq
  simp only [Circle.norm_coe,prod_const_one,mul_one] at heq
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')
  rw [h',← heq,Complex.ofReal_mul]

theorem pairFrame_exists (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A)
    (hθ : 0 < θ) (hp : d*θ < π) (hθg : pairGap d A θ = gap d 2 c A) :
    let C := c * (1-(Circle.exp θ : ℂ)^d)
    ∃ u : Circle, C * (u : ℂ)^d = ↑‖C‖ := by
  obtain ⟨w,v,hw,he⟩ := gap_attained d 2 c hA.le
  obtain ⟨p,_,h⟩ := pairFrame hd hc hA hθ hp hθg w v hw he
  obtain ⟨u,hu⟩ := circle_pow_surjective (by omega : 0 < d) (∏ i, p i)
  change u ^ d = ∏ i, p i at hu
  have ht : (u : ℂ)^d = ∏ i, (p i : ℂ) := by
    rw [← Circle.coe_pow, hu]
    exact map_prod Circle.coeHom p univ
  exact ⟨u,by rw [ht]; exact h⟩

theorem pairModel (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A)
    (hθ : 0 < θ) (hp : d*θ < π) (hθg : pairGap d A θ = gap d 2 c A)
    (u : Circle) (hu : c * (1-(Circle.exp θ : ℂ)^d) * (u : ℂ)^d =
      ↑‖c * (1-(Circle.exp θ : ℂ)^d)‖) :
    CapModel c A d ![A*‖c‖,-(A*‖c‖)] ![u,Circle.exp θ*u] := by
  let a := A*‖c‖
  let z : Fin 2 → Circle := ![u,Circle.exp θ*u]
  have ha : 0 < a := mul_pos hA (norm_pos_iff.mpr hc)
  have hforward (w : Fin 2 → ℝ) (v : Fin 2 → Fin d → Circle)
      (hw : ∀ j, |w j| ≤ A * ‖c‖) (he : gapError c 2 (weightedSum w v) = gap d 2 c A) :
      ∃ q : Fin d → Circle, (∏ i, q i) = 1 ∧
        CapEquivalent w v ![a,-a] (fun j i => q i * z j) := by
    obtain ⟨p,hv,h⟩ := pairFrame hd hc hA hθ hp hθg w v hw he
    have ht : (∏ i, (p i : ℂ)) = (u : ℂ)^d :=
      mul_left_cancel₀ (pairPhase_ne hd hc hθ hp) (h.trans hu.symm)
    have ht' : (∏ i, p i) = u^d := by
      apply Circle.coe_injective
      rw [Circle.coe_pow,← ht]
      exact map_prod Circle.coeHom p univ
    refine ⟨fun i => p i/u, ?_,?_⟩
    · simp [prod_div_distrib,ht']
    · have hf : (fun j i => p i/u*z j) = ![p,fun i => Circle.exp θ*p i] := by
        funext j i
        fin_cases j
        · simp [z]
        · change p i/u * (Circle.exp θ*u) = Circle.exp θ*p i
          rw [← mul_assoc,mul_right_comm,div_mul_cancel,mul_comm]
      rwa [hf]
  refine ⟨?_,?_,pairStable hd ha u hθ hp,hforward⟩
  · intro j
    change |(![a,-a] : Fin 2 → ℝ) j| ≤ a
    fin_cases j <;> simp [abs_of_pos ha]
  · obtain ⟨w,v,hw,he⟩ := gap_attained d 2 c hA.le
    obtain ⟨q,hq,hv⟩ := hforward w v hw he
    have hm : CapMinimum c 2 A (weightedSum w v) := ⟨⟨w,v,hw,rfl⟩,he⟩
    have hi : ∏ i, (q⁻¹) i = 1 := by simp [prod_inv_distrib,hq]
    have hr := hm.rotate q⁻¹ hi
    rw [hv.sum,← capRotate_weighted q ![a,-a] (fun j _ => z j),← capRotate_mul,
      inv_mul_cancel,capRotate_one] at hr
    exact hr

/-- A signed power representative with the optimizing angle, and all
minimizing decompositions at every positive cap. -/
theorem gap_pair_model (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A) :
    ∃ (θ : ℝ) (u : Circle), 0 < θ ∧ d*θ < π ∧ pairGap d A θ = gap d 2 c A ∧
      c * (1-(Circle.exp θ : ℂ)^d) * (u : ℂ)^d = ↑‖c * (1-(Circle.exp θ : ℂ)^d)‖ ∧
      CapModel c A d ![A*‖c‖,-(A*‖c‖)] ![u,Circle.exp θ*u] := by
  obtain ⟨θ,hθ,hp,hg,_⟩ := gap_pair_angle hd hc hA
  obtain ⟨u,hu⟩ := pairFrame_exists hd hc hA hθ hp hg
  exact ⟨θ,u,hθ,hp,hg,hu,pairModel hd hc hA hθ hp hg u hu⟩

theorem gap_pair_classification (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A) :
    Nonempty ((Fin (d-1) → Circle) ≃ₜ {Y : Arr ℝ (format d) // CapMinimum c 2 A Y}) ∧
    Nat.card {Y : Arr ℝ (format d) // CapMinimum c 2 A Y ∧ Symmetric Y} = d := by
  obtain ⟨_,_,_,_,_,_,hm⟩ := gap_pair_model hd hc hA
  exact hm.classification (by omega)

/-- Even a representation with no a priori coefficient bound must belong to
the same orbit if its tensor is a capped minimizer. -/
theorem gap_pair_representations (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A)
    (hθ : 0 < θ) (hp : d*θ < π) (hθg : pairGap d A θ = gap d 2 c A)
    (u : Circle) (hu : c * (1-(Circle.exp θ : ℂ)^d) * (u : ℂ)^d =
      ↑‖c * (1-(Circle.exp θ : ℂ)^d)‖) (w : Fin 2 → ℝ) (v : Fin 2 → Fin d → Circle) :
    CapMinimum c 2 A (weightedSum w v) ↔
      ∃ q : Fin d → Circle, (∏ i, q i) = 1 ∧ CapEquivalent w v ![A*‖c‖,-(A*‖c‖)]
        (fun j i => q i * (![u,Circle.exp θ*u] : Fin 2 → Circle) j) := by
  have hm := pairModel hd hc hA hθ hp hθg u hu
  rw [hm.tensors]
  constructor
  · rintro ⟨q,hq,he⟩
    rw [capRotate_weighted] at he
    exact ⟨q,hq,(pairRotate_unique hd (mul_pos hA (norm_pos_iff.mpr hc)) u hθ hp q he.symm).symm⟩
  · rintro ⟨q,hq,hv⟩
    refine ⟨q,hq,?_⟩
    rw [capRotate_weighted]
    exact hv.sum

theorem gap_pair_unique (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A)
    {w w' : Fin 2 → ℝ} {v v' : Fin 2 → Fin d → Circle}
    (hm : CapMinimum c 2 A (weightedSum w v)) :
    weightedSum w v = weightedSum w' v' ↔ CapEquivalent w v w' v' := by
  obtain ⟨θ,u,hθ,hp,he,hu,_⟩ := gap_pair_model hd hc hA
  obtain ⟨q,_,h⟩ := (gap_pair_representations hd hc hA hθ hp he u hu w v).mp hm
  exact ⟨fun ht => h.trans (pairRotate_unique hd (mul_pos hA (norm_pos_iff.mpr hc))
    u hθ hp q (h.sum.symm.trans ht)),CapEquivalent.sum⟩

end FlatteningBorderRank.RealExample
end
end
