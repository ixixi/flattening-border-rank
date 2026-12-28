module

public import FlatteningBorderRank.Algebra.Conjugation
public import FlatteningBorderRank.Interpolation.Combine
public import FlatteningBorderRank.Assembly

/-! # Exact interpolation for individual components and conjugate pairs -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Presentation
open SimApprox ComplexConjugate

variable {d r k s n l : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [Field 𝕂]
  {X : Arr 𝕂 m} (p : Presentation r X k) (φ : 𝕂 →+* ℂ)

/-- Complex-valued contribution of a single primary space. -/
def evaluate (lam : Fin (k-1) → ℂ) (w : Coord m p.K → Jet k s) : Arr ℂ m :=
  fun a => (w (fun i => a i.val)).L (p.product φ lam a)

theorem evaluation_sum (D : SpectralData (p.generators φ))
    (ψ : ℂ →+ 𝕂) (hψ : ∀ x, ψ (φ x) = x) :
    X = ∑ h, fun a => ψ (p.evaluate φ (D.lam h) (fun x => p.jet φ D x h) a) := by
  ext a
  rw [Finset.sum_apply, ← map_sum, ← hψ (X a), p.expansion φ D]
  rfl

/-- Sample a jet over the ground field. For a real eigenvalue tuple, the
complex affine rule already takes real values on every real line. -/
theorem ordinary_rank (hm : ∀ i, m i ≤ l)
    (ψ : ℂ →+ 𝕂) (hmul : ∀ z x, ψ (z * φ x) = ψ z * x)
    (lam : Fin (k-1) → ℂ) (w : Coord m p.K → Jet k s)
    {F : Type} [Field F] {φ' : F →+* ℂ} (R : LiftRule φ' s n)
    (σ : F → 𝕂)
    (hσ : ∀ i b x j, let z := R.atPoint (p.constantTerm φ lam i b) (p.linearTerm φ x i b) j
      φ' z = φ (σ z)) :
    RankLE (l ^ (p.K.card - 1) * ((p.Kᶜ.card * n + 1) * count (k-1) s))
      (m := m) (fun a => ψ (p.evaluate φ lam w a)) := by
  obtain ⟨g⟩ := directions_exist p.hk s
  let v (t : g.U × Fin (p.Kᶜ.card * n + 1)) (i : Fin d) (b : Fin (m i)) :=
    σ (R.atPoint (p.constantTerm φ lam i b) (p.linearTerm φ (g.ξ t.1) i b) t.2.val)
  let f (x : Coord m p.K) (t : g.U × Fin (p.Kᶜ.card * n + 1)) :=
    ψ ((w x).factor g t.1 R.node t.2)
  refine (rank_of_separated p.K p.hK hm f v ?_).mono ?_
  · intro a
    rw [evaluate, Jet.ordinary _ g R _ p.Kᶜ
      (fun _ i => p.constantTerm φ lam i (a i))
      (fun u i => p.linearTerm φ (g.ξ u) i (a i))
      (p.line_product φ g a lam), Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hu := fun i => hσ i (a i) (g.ξ u) j.val
    dsimp only at hu
    simp only [map_prod, hu]
    rw [← map_prod φ, hmul]
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm (Fintype.card g.U)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g.card)

theorem complement_size : p.Kᶜ.card + 1 ≤ d := by
  have hk := Finset.card_pos.mpr p.hK
  have hk' := p.K.card_le_univ
  rw [Finset.card_compl, Fintype.card_fin]
  rw [Fintype.card_fin] at hk'
  omega

theorem ordinaryComplexBy {Y : Arr ℂ m} (q : Presentation r Y k) (hm : ∀ i, m i ≤ l)
    (C : ℕ → ℕ) (hC : ∀ a b, C a + C b ≤ C (a+b))
    (fixed : ∀ s, 0 < s → count (k-1) s ≤ C s) :
    RankLE (l ^ (q.K.card - 1) * (q.Kᶜ.card+1) * C r) Y := by
  obtain ⟨E⟩ := q.spectral (RingHom.id ℂ)
  let ψ := AddMonoidHom.id ℂ
  conv => rhs; rw [q.evaluation_sum (RingHom.id ℂ) E ψ (fun _ => rfl)]
  apply rank_orbits_by C hC E.s E.total_eq (fun h a => ψ (q.evaluate (RingHom.id ℂ)
    (E.lam h) (fun x => q.jet (RingHom.id ℂ) E x h) a)) id (fun _ => rfl)
  · intro h _
    refine (q.ordinary_rank (RingHom.id ℂ) hm ψ (fun _ _ => rfl)
      _ _ (complexRule (E.s h)) id (fun _ _ _ _ => rfl)).mono ?_
    rw [Nat.mul_assoc, Nat.mul_one]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul le_rfl (fixed _ (E.pos h)))
  · exact fun _ h => (h rfl).elim

theorem ordinaryComplexAt {Y : Arr ℂ m} (q : Presentation r Y k) (hm : ∀ i, m i ≤ l) :
    RankLE (l ^ (q.K.card - 1) * (q.Kᶜ.card+1) * count k r) Y := by
  have hr := q.hr
  rw [← budget_pos (by omega : 0 < r)]
  exact q.ordinaryComplexBy hm (budget k) (budget_superadd q.hk)
    (fun s hs => by rw [budget_pos hs]; exact direction_le_count q.hk hs)

theorem ordinaryComplex {Y : Arr ℂ m} (q : Presentation r Y k) (hm : ∀ i, m i ≤ l) :
    RankLE (l ^ (q.K.card - 1) * d * count k r) Y :=
  (q.ordinaryComplexAt hm).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q.complement_size))

variable {Y : Arr ℝ m} (q : Presentation r Y k)
local notation "ρ" => Complex.ofRealHom

private theorem real_node (lam : Fin (k-1) → ℂ) (hl : ∀ j, conj (lam j) = lam j)
    (i : Fin d) (b : Fin (m i)) (x : Fin (k-1) → ℝ) (j : ℕ) :
    let z := (complexRule s).atPoint (q.constantTerm ρ lam i b) (q.linearTerm ρ x i b) j
    z = ρ z.re := by
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  simp [complexRule, constantTerm, linearTerm, hl]

private theorem real_pair (hm : ∀ i, m i ≤ l)
    (hs : 0 < s) (lam : Fin (k-1) → ℂ)
    (w v : Coord m q.K → Jet k s) :
    RankLE (m := m) (l ^ (q.K.card - 1) * (q.Kᶜ.card+1) * ((2*s-1) * count (k-1) s))
      ((fun a => (q.evaluate ρ lam w a).re) +
        (fun a => (q.evaluate ρ (fun i => conj (lam i)) v a).re)) := by
  have hpair :
      (fun a => (q.evaluate ρ lam w a).re) +
        (fun a => (q.evaluate ρ (fun i => conj (lam i)) v a).re) =
      fun a => Complex.reAddGroupHom (q.evaluate ρ lam (fun x => (w x).pair (v x)) a) := by
    funext a
    simp [evaluate, Jet.pair, q.conj_product]
  obtain ⟨R⟩ := realRule_exists s
  rw [hpair]
  refine (q.ordinary_rank ρ hm Complex.reAddGroupHom
    (fun z x => by simp [Complex.mul_re]) _ _ R id (fun _ _ _ _ => rfl)).mono ?_
  have hcost : q.Kᶜ.card * (2 * s - 1) + 1 ≤ (q.Kᶜ.card+1) * (2 * s - 1) :=
    (Nat.add_le_add_left (by omega : 1 ≤ 2 * s - 1) _).trans
      (by simpa only [Nat.add_mul, one_mul] using (le_rfl : (q.Kᶜ.card+1) * (2 * s - 1) ≤ _))
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hcost).trans ?_)
  rw [Nat.mul_assoc]

theorem ordinaryRealBy (hm : ∀ i, m i ≤ l)
    (C : ℕ → ℕ) (hC : ∀ a b, C a + C b ≤ C (a+b))
    (fixed : ∀ s, 0 < s → count (k-1) s ≤ C s)
    (paired : ∀ s, 0 < s → s + s ≤ r → (2*s-1) * count (k-1) s ≤ C (s+s)) :
    RankLE (l ^ (q.K.card - 1) * (q.Kᶜ.card+1) * C r) Y := by
  obtain ⟨D⟩ := q.spectral ρ
  obtain ⟨τ, ht, hl, hs⟩ := q.conjugation D
  conv => rhs; rw [q.evaluation_sum ρ D Complex.reAddGroupHom (fun _ => rfl)]
  apply rank_orbits_by C hC D.s D.total_eq (fun h a => (q.evaluate ρ
    (D.lam h) (fun x => q.jet ρ D x h) a).re) τ ht
  · intro h hh
    have hfix := hl h
    rw [hh] at hfix
    refine (q.ordinary_rank ρ hm Complex.reAddGroupHom (fun z x => by simp [Complex.mul_re])
      (D.lam h) _ (complexRule (D.s h)) Complex.re
      (q.real_node _ (fun j => congrFun hfix.symm j))).mono ?_
    rw [Nat.mul_assoc, Nat.mul_one]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul le_rfl (fixed _ (D.pos h)))
  · intro h _ hle
    rw [hl h]
    generalize hw : (fun x => q.jet ρ D x (τ h)) = w
    clear hw
    have hv := hs h
    generalize D.s (τ h) = s at hv hle w ⊢
    subst s
    exact (q.real_pair hm (D.pos h) _ _ _).mono (Nat.mul_le_mul_left _ (paired _ (D.pos h) hle))

theorem ordinaryRealAt (hm : ∀ i, m i ≤ l) :
    RankLE (l ^ (q.K.card - 1) * (q.Kᶜ.card+1) * count k r) Y := by
  have hr := q.hr
  rw [← budget_pos (by omega : 0 < r)]
  exact q.ordinaryRealBy hm (budget k) (budget_superadd q.hk)
    (fun s hs => by rw [budget_pos hs]; exact direction_le_count q.hk hs)
    (fun s _ _ => (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans (direction_pair_cost q.hk s))

theorem ordinaryReal (hm : ∀ i, m i ≤ l) :
    RankLE (l ^ (q.K.card - 1) * d * count k r) Y :=
  (q.ordinaryRealAt hm).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q.complement_size))

end FlatteningBorderRank.Presentation
end
end
