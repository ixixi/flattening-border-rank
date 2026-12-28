module

public import FlatteningBorderRank.Support
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # A dimension obstruction in three axes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Cube
open SimApprox MvPolynomial

variable {n k r : ℕ}

/-- More output coordinates than parameters force a nontrivial polynomial relation. -/
theorem relation {ι σ : Type} [Fintype ι] [Fintype σ]
    (f : ι → MvPolynomial σ ℂ) (h : Fintype.card σ < Fintype.card ι) :
    ∃ p : MvPolynomial ι ℂ, p ≠ 0 ∧ aeval f p = 0 := by
  have hn : ¬ AlgebraicIndependent ℂ f := by
    intro hi
    have hc := hi.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
      Cardinal.mk_fintype] at hc
    exact h.not_ge (by exact_mod_cast hc)
  unfold AlgebraicIndependent Function.Injective at hn
  push Not at hn
  obtain ⟨p,q,hpq,hne⟩ := hn
  exact ⟨p-q, sub_ne_zero.mpr hne, by rw [map_sub, hpq, sub_self]⟩

abbrev format (r : ℕ) : Fin 3 → ℕ := fun _ => r
abbrev Param (n k : ℕ) := Fin k × (Fin n ⊕ Fin n ⊕ Fin (n+1))

/-- The first two factors have leading entry one, with both scalars on the third. -/
def chart (a : FullIdx (format (n+1))) : MvPolynomial (Param n k) ℂ :=
  ∑ t : Fin k,
    Fin.cons (α := fun _ => MvPolynomial (Param n k) ℂ) 1
      (fun i => X (t, .inl i)) (a 0) *
    Fin.cons (α := fun _ => MvPolynomial (Param n k) ℂ) 1
      (fun i => X (t, .inr (.inl i))) (a 1) * X (t, .inr (.inr (a 2)))

abbrev Factors (n k : ℕ) := Fin k × Fin 3 × Fin (n+1)

def full (a : FullIdx (format (n+1))) : MvPolynomial (Factors n k) ℂ :=
  ∑ t : Fin k, ∏ i : Fin 3, X (t,i,a i)

theorem normalize (x : Factors n k → ℂ) (hx : ∀ j, x j ≠ 0) :
    ∃ y : Param n k → ℂ, ∀ a : FullIdx (format (n+1)),
      eval x (full a) = eval y (chart a) := by
  let y : Param n k → ℂ := fun (t, j) => match j with
    | .inl i => x (t,0,i.succ) / x (t,0,0)
    | .inr (.inl i) => x (t,1,i.succ) / x (t,1,0)
    | .inr (.inr i) => x (t,0,0) * x (t,1,0) * x (t,2,i)
  refine ⟨y, fun a => ?_⟩
  simp only [full, chart, map_sum, Fin.prod_univ_three, map_mul, eval_X]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h₀ (b : Fin (n+1)) : eval y (Fin.cons (α := fun _ => MvPolynomial (Param n k) ℂ)
      1 (fun i => X (t, .inl i)) b) = x (t,0,b) / x (t,0,0) := by
    cases b using Fin.cases <;> simp [y, div_self (hx _)]
  have h₁ (b : Fin (n+1)) : eval y (Fin.cons (α := fun _ => MvPolynomial (Param n k) ℂ)
      1 (fun i => X (t, .inr (.inl i))) b) = x (t,1,b) / x (t,1,0) := by
    cases b using Fin.cases <;> simp [y, div_self (hx _)]
  rw [h₀, h₁]
  dsimp [y]
  field_simp [hx]

private theorem substitute {ι σ : Type} (f : ι → MvPolynomial σ ℂ) (x : σ → ℂ)
    (p : MvPolynomial ι ℂ) : eval x (aeval f p) = eval (fun i => eval x (f i)) p :=
  comp_aeval_apply f (aeval x) p

theorem relation_full {p : MvPolynomial (FullIdx (format (n+1))) ℂ}
    (hp : aeval (chart (k := k)) p = 0) : aeval (full (k := k)) p = 0 := by
  apply MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ)
    (fun _ => (Set.finite_singleton _).infinite_compl)
  intro x hx
  obtain ⟨y, hy⟩ := normalize x (fun j => hx j (Set.mem_univ _))
  rw [substitute, funext hy, ← substitute, hp, map_zero, map_zero]

theorem relation_rank {p : MvPolynomial (FullIdx (format (n+1))) ℂ}
    (hp : aeval (full (k := k)) p = 0) {Y : Arr ℂ (format (n+1))} (h : RankLE k Y) :
    eval Y p = 0 := by
  obtain ⟨l, hl, v, hv⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  let x : Factors n (l+j) → ℂ := fun (t,i,b) =>
    Fin.addCases (motive := fun _ => ℂ) (fun t => v t i b) (fun _ => 0) t
  have hx : (fun a => eval x (full a)) = Y := by
    funext a
    rw [hv, full, map_sum, Fin.sum_univ_add]
    simp [x, Fin.prod_univ_three]
  rw [← hx, ← substitute, hp, map_zero]

private theorem eval_continuous {ι : Type} (p : MvPolynomial ι ℂ) :
    Continuous (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

theorem continuous_obstruction (f : Arr ℂ (format r) → ℂ) (hc : Continuous f)
    (hz : ∀ Z, RankLE k Z → f Z = 0) {Y : Arr ℂ (format r)} (h : BorderRankLE k Y) :
    f Y = 0 := by
  by_contra hn
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := Y)) _ (norm_pos_iff.mpr hn)
  obtain ⟨Z, hZ, he⟩ := h _ (pow_pos hδ 2)
  have hclose : dist Z Y < δ := by
    rw [dist_comm, dist_pi_lt_iff hδ]
    intro a
    rw [dist_eq_norm]
    have ha : ‖Y a - Z a‖ ^ 2 ≤ sqF (Y - Z) :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖(Y-Z) i‖) (Finset.mem_univ a)
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (ha.trans_lt he)
  have hh := hdist hclose
  simp [hz Z hZ] at hh

theorem relation_border {p : MvPolynomial (FullIdx (format (n+1))) ℂ}
    (hp : aeval (full (k := k)) p = 0) {Y : Arr ℂ (format (n+1))} (h : BorderRankLE k Y) :
    eval Y p = 0 := by
  exact continuous_obstruction _ (eval_continuous p) (fun _ => relation_rank hp) h

theorem allCuts {𝕂 : Type} [Field 𝕂] (hr : 1 ≤ r) (Y : Arr 𝕂 (format r)) : AllCuts r Y := by
  have small (S : Finset (Fin 3)) (h : S.card ≤ 1) : Fintype.card (Coord (format r) S) ≤ r := by
    rw [Fintype.card_pi]
    simp only [format, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    simpa using Nat.pow_le_pow_right hr h
  intro S
  by_cases hs : S.card ≤ 1
  · exact (flat S Y).rank_le_card_height.trans (small S hs)
  exact (flat S Y).rank_le_card_width.trans (small Sᶜ (by
    rw [Finset.card_compl, Fintype.card_fin]
    omega))

/-- Real entries already suffice to obstruct the complex border-rank budget. -/
theorem lower (hr : 1 ≤ r) (hk : k * (3 * r - 2) < r ^ 3) :
    ∃ Y : Arr ℝ (format r), AllCuts r Y ∧
      ¬ BorderRankLE (m := format r) k (fun a => (Y a : ℂ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hc : Fintype.card (Param n k) < Fintype.card (FullIdx (format (n+1))) := by
    change _ < Fintype.card (Fin 3 → Fin (n+1))
    simpa only [Param, Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin,
      show n + (n + (n + 1)) = 3 * (n+1) - 2 by omega] using hk
  obtain ⟨p, hne, hp⟩ := relation (chart (k := k) (n := n)) hc
  by_contra! h
  apply hne
  refine MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) ?_
  intro x hx
  choose Y hy using fun i => hx i (Set.mem_univ i)
  rw [← funext hy, map_zero]
  exact relation_border (relation_full hp) (h Y (allCuts hr Y))

theorem lower_complex (hr : 1 ≤ r) (hk : k * (3 * r - 2) < r ^ 3) :
    ∃ Y : Arr ℂ (format r), AllCuts r Y ∧ ¬ BorderRankLE k Y := by
  obtain ⟨Y, h, hn⟩ := lower hr hk
  exact ⟨_, allCuts_complexify h, hn⟩

/-- Necessary size of any uniform complex border rank bound. -/
theorem universal_bound (hr : 1 ≤ r) (cap : ∀ Y : Arr ℂ (format r), AllCuts r Y → BorderRankLE k Y) :
    r ^ 3 ≤ k * (3 * r - 2) := by
  by_contra! h
  obtain ⟨Y, hy, hn⟩ := lower_complex hr h
  exact hn (cap Y hy)

theorem exceeds (hr : 3 ≤ r) :
    ∃ Y : Arr ℂ (format r), AllCuts r Y ∧ ¬ BorderRankLE r Y := by
  apply lower_complex (by omega)
  rw [pow_succ', sq]
  apply Nat.mul_lt_mul_of_pos_left _ (by omega)
  have := Nat.mul_le_mul_right r hr
  omega

theorem three :
    ∃ Y : Arr ℝ (format 3), AllCuts 3 Y ∧
      ¬ BorderRankLE (m := format 3) 3 (fun a => (Y a : ℂ)) :=
  lower (by decide) (by decide)

theorem four :
    ∃ Y : Arr ℝ (format 4), AllCuts 4 Y ∧
      ¬ BorderRankLE (m := format 4) 6 (fun a => (Y a : ℂ)) :=
  lower (by decide) (by decide)

end FlatteningBorderRank.Cube
end
end
