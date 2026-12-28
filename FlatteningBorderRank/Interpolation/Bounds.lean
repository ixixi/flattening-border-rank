module

public import FlatteningBorderRank.Interpolation.Ordinary

/-! # Rank bounds for a commuting presentation -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Presentation
open SimApprox

variable {d r l : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [Field 𝕂] {X : Arr 𝕂 m}

theorem cost (p : Presentation r X) :
    r ^ (p.K.card - 1) * count r r ≤ FlatteningBorderRank.K r := by
  have hr := p.hr
  have hk := p.hcard
  unfold FlatteningBorderRank.K count
  rw [two_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem binaryCost (p : Presentation r X) (hk : p.K.card ≤ 2 * (r - 1)) :
    2 ^ (p.K.card - 1) * count r r ≤ binaryK r := by
  unfold binaryK count
  rw [two_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

variable {k : ℕ}

theorem approx_rank {Y : Arr ℂ m} (q : Presentation r Y k) (hm : ∀ i, m i ≤ l)
    (E : SpectralData (q.generators (RingHom.id ℂ))) (gr : ∀ i, Grid k (E.s i)) (t : ℂ) :
    RankLE (l ^ (q.K.card - 1) * count k r) (q.approx E gr t) := by
  have hr := q.hr
  refine (rank_of_separated q.K q.hK hm (I := Σ i, (gr i).U)
    (fun x j => (q.jet (RingHom.id ℂ) E x j.1).weight (gr j.1) t j.2)
    (fun j i b => MvPolynomial.eval (fun k => t * (gr j.1).ξ j.2 k)
      (q.affine (RingHom.id ℂ) (E.lam j.1) i b)) (fun _ => rfl)).mono ?_
  rw [Fintype.card_sigma]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ i, budget k (E.s i) := Finset.sum_le_sum fun i _ => by
      rw [budget_pos (E.pos i)]
      exact (gr i).card
    _ ≤ budget k (∑ i, E.s i) := budget_sum_le q.hk E.s Finset.univ
    _ = _ := by rw [E.total_eq, budget_pos (by omega : 0 < r)]

/-- All components use the same degeneration parameter. -/
theorem border {Y : Arr ℂ m} (q : Presentation r Y k) (hm : ∀ i, m i ≤ l) :
    BorderRankLE (l ^ (q.K.card - 1) * count k r) Y := by
  obtain ⟨E⟩ := q.spectral (RingHom.id ℂ)
  let gr := fun i => Classical.choice (grid_exists k (E.s i))
  intro η hη
  obtain ⟨t, ht⟩ := ((q.approx_error E gr).eventually_lt_const hη).exists
  exact ⟨q.approx E gr t, q.approx_rank hm E gr t, ht⟩

theorem ordinaryCost {x : ℕ} (p : Presentation r X k)
    (h : l ^ (p.K.card - 1) * count k r ≤ x) :
    l ^ (p.K.card - 1) * d * count k r ≤ d * x := by
  rw [Nat.mul_comm _ d, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

end FlatteningBorderRank.Presentation
end
end
