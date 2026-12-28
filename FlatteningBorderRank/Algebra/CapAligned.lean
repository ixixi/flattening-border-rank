module

public import FlatteningBorderRank.Algebra.CapFrame

/-! # A common list of slopes with signed coefficients -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {A t : ℝ}

/-- Data in the original frames, retaining the orientation of each factor. -/
structure CapAligned (c : ℂ) (A t : ℝ) (w : Fin k → ℝ) (v : Fin k → Fin d → Circle)
    (e : Equiv.Perm (Fin k)) (u : Fin d → Circle) (b x : Fin k → ℝ) : Prop where
  center : ∑ j, x j = 0
  slope : ∀ j i, across (u i) (v (e j) i) = along (u i) (v (e j) i) * (t*x j)
  weight : ∀ j, b j = w (e j) / (A * ‖c‖) * ∏ i, along (u i) (v (e j) i)
  ratio : ∀ j, |w (e j)| = A * ‖c‖ * (|b j| * Real.sqrt (1 + (t*x j)^2) ^ d)
  cap : ∀ j, b j ^ 2 * (1 + t^2 * x j ^2)^d ≤ 1
  coord : ∀ S : Finset (Fin d), t^(k-1) * gapCoord c u (weightedSum w v) S =
    t^S.card * ∑ j, b j * x j ^ S.card

/-- A constant frame with the same total phase as a tuple of frames. -/
theorem capCommonFrame (hd : 0 < d) (u : Fin d → Circle) :
    ∃ z : Circle, ∀ (c : ℂ) (m : ℕ),
      gapPhase c (fun _ : Fin d => z) m = gapPhase c u m := by
  obtain ⟨z, hz⟩ := circle_pow_surjective hd (∏ i, u i)
  change z ^ d = ∏ i, u i at hz
  refine ⟨z, fun c m => ?_⟩
  have hp : (∏ i, (u i : ℂ)) = ((∏ i, u i : Circle) : ℂ) :=
    (map_prod Circle.coeHom u univ).symm
  simp only [gapPhase, prod_const, card_univ, Fintype.card_fin, hp, ← Circle.coe_pow, hz]

/-- A feasible symmetric competitor with prescribed scaled coefficients. -/
theorem capComparison (hd : 0 < d) (hc : c ≠ 0) (hA : 0 < A) (ht : 0 < t)
    (htA : t^(k-1) = A⁻¹) (u : Fin d → Circle) {b x : Fin k → ℝ}
    (hb : ∀ j, b j ^ 2 * (1 + t^2 * x j ^2)^d ≤ 1) :
    symGap d k c A ≤ (∑ S : Finset (Fin d),
      (t^S.card * (∑ j, b j * x j ^ S.card) / t^(k-1) - gapPhase c u S.card)^2) -
      binTail d k := by
  obtain ⟨z,hz⟩ := capCommonFrame hd u
  obtain ⟨w,v,_,hw,hs⟩ := capConstruct hc hA ht htA z hb
  refine (symGap_min d k c hA.le).2 ⟨w,v,hw,?_⟩
  rw [gapError, gapCoord_square c (fun _ => z)]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [hz c S.card, ← hs S, mul_div_cancel_left₀ _ (pow_ne_zero _ ht.ne')]

end FlatteningBorderRank.RealExample
end
end
