module

public import FlatteningBorderRank.LocalLower

/-! # Selected-coordinate obstructions in arbitrary positive dimensions -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Unequal
open SimApprox MvPolynomial

variable {d k : ℕ} {n : Fin d → ℕ}

abbrev Param (n : Fin d → ℕ) (k : ℕ) := Fin k × Option (Σ i, Fin (n i))
abbrev Factors (n : Fin d → ℕ) (k : ℕ) := Fin k × (Σ i, Fin (n i+1))

/-- All factors have leading entry one, with one scalar for the whole product. -/
def chart (a : (i : Fin d) → Fin (n i+1)) : MvPolynomial (Param n k) ℂ :=
  ∑ t : Fin k, X (t, none) * ∏ i : Fin d,
    Fin.cons (α := fun _ => MvPolynomial (Param n k) ℂ) 1
      (fun j => X (t, some ⟨i,j⟩)) (a i)

def full (a : (i : Fin d) → Fin (n i+1)) : MvPolynomial (Factors n k) ℂ :=
  ∑ t : Fin k, ∏ i : Fin d, X (t,⟨i,a i⟩)

theorem normalize (x : Factors n k → ℂ) (hx : ∀ j, x j ≠ 0) :
    ∃ y : Param n k → ℂ, ∀ a : (i : Fin d) → Fin (n i+1),
      eval x (full a) = eval y (chart a) := by
  let y : Param n k → ℂ := fun (t, j) => match j with
    | none => ∏ i, x (t,⟨i,0⟩)
    | some ⟨i,b⟩ => x (t,⟨i,b.succ⟩) / x (t,⟨i,0⟩)
  refine ⟨y, fun a => ?_⟩
  simp only [full, chart, map_sum, map_mul, map_prod, eval_X]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ = (∏ i, x (t,⟨i,0⟩)) * _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases a i using Fin.cases <;> simp [y, mul_div_cancel₀ _ (hx _)]

theorem relation_full {S : Finset ((i : Fin d) → Fin (n i+1))} {p : MvPolynomial S ℂ}
    (hp : aeval (fun a : S => chart (n := n) (k := k) a.val) p = 0) :
    aeval (fun a : S => full (n := n) (k := k) a.val) p = 0 := by
  apply MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ)
    (fun _ => (Set.finite_singleton _).infinite_compl)
  intro x hx
  obtain ⟨y, hy⟩ := normalize x (fun j => hx j (Set.mem_univ _))
  have he (a : S) : aeval x (full a.val) = aeval y (chart a.val) := hy _
  change aeval x _ = aeval x 0
  rw [comp_aeval_apply, funext he, ← comp_aeval_apply, hp, map_zero, map_zero]

theorem relation_rank (hd : 0 < d) {S : Finset ((i : Fin d) → Fin (n i+1))} {p : MvPolynomial S ℂ}
    (hp : aeval (fun a : S => full (n := n) (k := k) a.val) p = 0)
    {Y : Arr ℂ (fun i => n i+1)} (h : RankLE k Y) :
    eval (fun a : S => Y a.val) p = 0 := by
  obtain ⟨l, hl, v, hv⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  let x : Factors n (l+j) → ℂ := fun (t,⟨i,b⟩) =>
    Fin.addCases (motive := fun _ => ℂ) (fun t => v t i b) (fun _ => 0) t
  have hx (a : S) : aeval x (full a.val) = Y a.val := by
    rw [hv, full, map_sum, Fin.sum_univ_add]
    simp [x, map_prod, hd.ne']
  change aeval (fun a : S => Y a.val) p = 0
  rw [← funext hx, ← comp_aeval_apply, hp, map_zero]

/-- A relation on selected entries persists under limits of full rank-k sums. -/
theorem relation_border (hd : 0 < d) {S : Finset ((i : Fin d) → Fin (n i+1))} {p : MvPolynomial S ℂ}
    (hp : aeval (fun a : S => full (n := n) (k := k) a.val) p = 0)
    {Y : Arr ℂ (fun i => n i+1)} (h : BorderRankLE k Y) :
    eval (fun a : S => Y a.val) p = 0 := by
  by_contra hn
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp
    ((LocalLower.continuous_eval p).continuousAt (x := fun a : S => Y a.val)) _ (norm_pos_iff.mpr hn)
  obtain ⟨Z, hZ, he⟩ := h _ (pow_pos hδ 2)
  have hclose : dist (fun a : S => Z a.val) (fun a : S => Y a.val) < δ := by
    rw [dist_comm, dist_pi_lt_iff hδ]
    intro a
    rw [dist_eq_norm]
    have ha : ‖Y a.val - Z a.val‖ ^ 2 ≤ sqF (Y - Z) :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖(Y-Z) i‖) (Finset.mem_univ a.val)
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (ha.trans_lt he)
  have hh := hdist hclose
  simp [relation_rank hd hp hZ] at hh

theorem obstruction (hd : 0 < d) {S : Finset ((i : Fin d) → Fin (n i+1))}
    (hk : k * ((∑ i, n i)+1) < S.card) :
    ∃ p : MvPolynomial S ℂ, p ≠ 0 ∧ ∀ Y : Arr ℂ (fun i => n i+1), BorderRankLE k Y →
      eval (fun a : S => Y a.val) p = 0 := by
  have hc : Fintype.card (Param n k) < Fintype.card S := by
    simpa only [Param, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_coe,Fintype.card_sigma] using hk
  obtain ⟨p, hne, hp⟩ := Cube.relation (fun a : S => chart (n := n) (k := k) a.val) hc
  exact ⟨p, hne, fun _ => relation_border hd (relation_full hp)⟩

end FlatteningBorderRank.Unequal
