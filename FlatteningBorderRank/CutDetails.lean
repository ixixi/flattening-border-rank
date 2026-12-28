module

public import FlatteningBorderRank.Panel
public import FlatteningBorderRank.Algebra.Conjugation

/-! # Sizes of the pivot sides and scalar weights for paired interpolation -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox ComplexConjugate MvPolynomial
variable {d r s : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [NontriviallyNormedField 𝕂]
  {Y : Arr 𝕂 m} (p : Pivot Y r)

theorem Pivot.Q_nonempty (hr : 2 ≤ r) : p.Q.Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  apply p.det
  apply Matrix.det_zero_of_column_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
  intro j
  simp only [minor, Matrix.of_apply, slice]
  apply congrArg (evalAt Y)
  funext i
  simp [mix, he]

theorem Pivot.sizes (hr : 2 ≤ r) :
    2 ≤ (p.P ∪ p.Q).card ∧ (p.P ∪ p.Q).card ≤ 2*(r-1) ∧
    2 ≤ d ∧ ∀ i, 1 ≤ m i := by
  have hp := Finset.card_pos.mpr (p.P_nonempty hr)
  have hq := Finset.card_pos.mpr (p.Q_nonempty hr)
  have hd : (p.P ∪ p.Q).card ≤ d := by simpa using (p.P ∪ p.Q).card_le_univ
  have hp' := p.hP
  have hq' := p.hQ
  rw [Finset.card_union_of_disjoint p.disj] at hd ⊢
  refine ⟨by omega,by omega,by omega,fun i => ?_⟩
  exact Nat.zero_lt_of_lt (p.u ⟨0,by omega⟩ i).isLt

/-- The double conjugation on functionals simply conjugates the scalar
weights of the second jet before adding them to the first. -/
theorem Jet.combine_weights (w v : Jet r s) (p : Multi r) :
    (w.L p + v.L (MvPolynomial.map (starRingEnd ℂ) p)).re =
    (∑ α : Low r s, (w.L (monomial α.val 1) + conj (v.L (monomial α.val 1))) *
      p.coeff α.val).re := by
  have he : (w.L p + v.L (MvPolynomial.map (starRingEnd ℂ) p)).re =
      ((w.pair v).L p).re := by simp [Jet.pair]
  rw [he, Jet.expand]
  simp [Jet.pair]

end FlatteningBorderRank
end
end
