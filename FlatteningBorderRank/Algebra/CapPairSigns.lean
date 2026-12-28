module

public import FlatteningBorderRank.Algebra.CapPairRigid
public import FlatteningBorderRank.Algebra.CapPermutations

/-! # Orienting two minimizing products by permutations and signs -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Real

variable {d : ℕ} {θ a A : ℝ} {c : ℂ}

/-- Absorb the signs of the two coefficients in one slot. -/
theorem pairNormalize (hd : 0 < d) (ha : 0 < a) (w : Fin 2 → ℝ)
    (v : Fin 2 → Fin d → Circle) (hw : ∀ j, |w j| = a) :
    ∃ x y : Fin d → Circle, CapEquivalent w v ![a,-a] ![x,y] := by
  let b : Fin 2 → ℝ := ![a,-a]
  have h (j : Fin 2) : ∃ (x : Fin d → Circle) (ε : Fin d → ℝ),
      (∀ i, |ε i| = 1) ∧ (∀ i, (v j i : ℂ) = (ε i : ℂ) * (x i : ℂ)) ∧
      w j * (∏ i, ε i) = b j := by
    have hb : |w j| = |b j| := by rw [hw]; fin_cases j <;> simp [b, abs_of_pos ha]
    rcases abs_eq_abs.mp hb with h|h
    · exact ⟨v j,fun _ => 1,by simp,by simp,by simp [h]⟩
    · let p : Fin d := ⟨0,hd⟩
      refine ⟨fun i => if i = p then -v j i else v j i,fun i => if i = p then -1 else 1,
        ?_,?_,?_⟩
      · intro i; by_cases hi : i = p <;> simp [hi]
      · intro i; by_cases hi : i = p <;> simp [hi]
      · simp [h]
  choose x ε hε hv hb using h
  refine ⟨x 0,x 1,Equiv.refl _,ε,hε,?_,hb⟩
  intro j i
  fin_cases j <;> exact hv _ _

/-- Exchange the terms and negate both products to reverse the relative angle. -/
theorem pairReverse (hd : 0 < d) (a : ℝ) (x : Fin d → Circle) (r : Circle) :
    ∃ y : Fin d → Circle, CapEquivalent ![a,-a] ![x,fun i => r⁻¹*x i]
      ![a,-a] ![y,fun i => r*y i] := by
  let p : Fin d := ⟨0,hd⟩
  let y := fun i => if i = p then -(r⁻¹*x i) else r⁻¹*x i
  refine ⟨y,Equiv.swap 0 1,fun _ i => if i = p then -1 else 1,?_,?_,?_⟩
  · intro j i; by_cases hi : i = p <;> simp [hi]
  · intro j i
    fin_cases j <;> by_cases hi : i = p <;> simp [y,hi]
  · intro j
    fin_cases j <;> simp

theorem pairOrient (hd : 3 ≤ d) (hθ : 0 < θ) (hp : d*θ < π) (a : ℝ)
    (x y : Fin d → Circle) (he : cos (d*θ) = (∏ i, (↑(y i * (x i)⁻¹) : ℂ)).re)
    (hr : ∏ i, (↑(y i * (x i)⁻¹) : ℂ).re = cos θ ^ d) :
    ∃ p : Fin d → Circle, CapEquivalent ![a,-a] ![x,y]
      ![a,-a] ![p,fun i => Circle.exp θ*p i] := by
  obtain ⟨t,ε,ht,hε,hp',hz⟩ := capCos_rigid hd hθ hp (fun i => y i * (x i)⁻¹) he hr
  have h : CapEquivalent ![a,-a] ![x,y] ![a,-a] ![x,fun i => Circle.exp t * x i] := by
    refine ⟨Equiv.refl _,![fun _ => 1,ε],?_,?_,?_⟩
    · intro j i
      fin_cases j
      · simp
      · exact hε i
    · intro j i
      fin_cases j
      · simp
      · change (y i : ℂ) = (ε i : ℂ) * ((↑(Circle.exp t * x i)) : ℂ)
        rw [Circle.coe_mul,← mul_assoc,← hz,← Circle.coe_mul,inv_mul_cancel_right]
    · intro j
      fin_cases j <;> simp [hp']
  rcases (abs_eq hθ.le).mp ht with h'|h'
  · subst t
    exact ⟨x,h⟩
  rw [h',Circle.exp_neg] at h
  obtain ⟨p,hp⟩ := pairReverse (by omega) a x (Circle.exp θ)
  exact ⟨p,h.trans hp⟩

/-- The direction of the first product now determines the second one.
The product of the first phases is constrained by a single complex equation. -/
theorem pairAligned (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A)
    (hθ : 0 < θ) (hp : d*θ < π) (hθg : pairGap d A θ = gap d 2 c A)
    (w : Fin 2 → ℝ) (v : Fin 2 → Fin d → Circle) (hw : ∀ j, |w j| ≤ A*‖c‖)
    (he : gapError c 2 (weightedSum w v) = gap d 2 c A) :
    let a := A*‖c‖
    ∃ p : Fin d → Circle,
      CapEquivalent w v ![a,-a] ![p,fun i => Circle.exp θ*p i] ∧
      c * (a:ℂ) * (1-(Circle.exp θ : ℂ)^d) * (∏ i, (p i : ℂ)) =
        ↑(‖c‖ * √(pairPhase d a a θ)) := by
  intro a
  have ha : 0 < a := mul_pos hA (norm_pos_iff.mpr hc)
  obtain ⟨x,y,h⟩ := pairNormalize (by omega) ha w v (gap_pair_saturation hd hc hA.le hw he)
  obtain ⟨hz,hr,_⟩ := pairSharp hd hc hA hθ hp hθg x y (by rwa [← h.sum])
  obtain ⟨p,hp'⟩ := pairOrient hd hθ hp a x y hz hr
  have hv := h.trans hp'
  refine ⟨p,hv,?_⟩
  have ht := (pairSharp hd hc hA hθ hp hθg p (fun i => Circle.exp θ*p i)
    (by rwa [← hv.sum])).2.2
  rw [← ht]
  simp only [Circle.coe_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  unfold a
  ring

end FlatteningBorderRank.RealExample
end
end
