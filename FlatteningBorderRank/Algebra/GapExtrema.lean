module

public import FlatteningBorderRank.Algebra.GapOdd
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Algebra.Polynomial

/-! # Alternating signs of a primitive and its critical points

Use a zero between successive test points to separate the extrema.
The endpoint values are zero throughout, so only the interior test points
require strict inequalities.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

variable {n : ℕ} {I H : ℝ[X]}

theorem primitive_extremum {l r z c : ℝ} (hd : derivative I = -H)
    (hl : I.eval l = 0) (hr : I.eval r = 0) (hz : z ∈ Set.Icc l r)
    (hs : 0 < c * I.eval z) :
    ∃ t ∈ Set.Ioo l r, H.eval t = 0 ∧ 0 < c * I.eval t := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hz⟩
    (continuous_const.mul I.continuous).continuousOn (f := fun x => c * I.eval x)
  have hp : 0 < c * I.eval t := hs.trans_le (hmax hz)
  have hlt := ht.1.lt_of_ne (fun e => by rw [← e, hl, mul_zero] at hp; exact hp.false)
  have hrt := ht.2.lt_of_ne (fun e => by rw [e, hr, mul_zero] at hp; exact hp.false)
  have he := IsLocalMax.hasDerivAt_eq_zero (hmax.isLocalMax (Icc_mem_nhds hlt hrt))
    ((I.hasDerivAt t).const_mul c)
  rw [hd, eval_neg, mul_neg, neg_eq_zero] at he
  exact ⟨t, ⟨hlt, hrt⟩, (mul_eq_zero.mp he).resolve_left (left_ne_zero_of_mul hp.ne'), hp⟩

theorem primitive_separator {z : Fin (n+1) → ℝ} (hz : StrictAnti z)
    (hl : I.eval (z 0) = 0) (hr : I.eval (z (Fin.last n)) = 0)
    (hs : ∀ i, ¬(i = 0 ∨ i = Fin.last n) → 0 < (-1:ℝ)^i.val * I.eval (z i))
    (j : Fin n) :
    ∃ r ∈ Set.Icc (z j.succ) (z j.castSucc), I.eval r = 0 := by
  have hlt := (Fin.strictAnti_iff_succ_lt.mp hz j).le
  by_cases h0 : j.castSucc = 0
  · exact ⟨_, ⟨hlt, le_rfl⟩, by rw [h0, hl]⟩
  by_cases hn : j.succ = Fin.last n
  · exact ⟨_, ⟨le_rfl, hlt⟩, by rw [hn, hr]⟩
  have h1 := hs j.castSucc (by simp [h0])
  have h2 := hs j.succ (by simp [hn])
  rw [Fin.val_succ, pow_succ] at h2
  rw [Fin.val_castSucc] at h1
  rcases neg_one_pow_eq_or ℝ j.val with he | he
  · rw [he] at h1 h2
    exact intermediate_value_Icc hlt I.continuousOn (show (0:ℝ) ∈
      Set.Icc (I.eval (z j.succ)) (I.eval (z j.castSucc)) from ⟨by linarith, by linarith⟩)
  · rw [he] at h1 h2
    exact intermediate_value_Icc' hlt I.continuousOn (show (0:ℝ) ∈
      Set.Icc (I.eval (z j.castSucc)) (I.eval (z j.succ)) from ⟨by linarith, by linarith⟩)

/-- A sign-preserving transfer from the test points to a full list of roots. -/
theorem primitive_alternation {z : Fin (n+1) → ℝ} (hz : StrictAnti z)
    (hd : derivative I = -H) (hl : I.eval (z 0) = 0) (hr : I.eval (z (Fin.last n)) = 0)
    (h0 : H.eval (z 0) = 0) (hn : H.eval (z (Fin.last n)) = 0)
    (hs : ∀ i, ¬(i = 0 ∨ i = Fin.last n) → 0 < (-1:ℝ)^i.val * I.eval (z i)) :
    ∃ x : Fin (n+1) → ℝ, StrictAnti x ∧ x 0 = z 0 ∧ x (Fin.last n) = z (Fin.last n) ∧
      (∀ i, H.eval (x i) = 0) ∧
      ∀ i, ¬(i = 0 ∨ i = Fin.last n) → 0 < (-1:ℝ)^i.val * I.eval (x i) := by
  choose r hrz hrI using primitive_separator hz hl hr hs
  have h (i : Fin (n+1)) :
      ∃ t, H.eval t = 0 ∧ (i = 0 ∨ i = Fin.last n → t = z i) ∧
        (¬(i = 0 ∨ i = Fin.last n) → 0 < (-1:ℝ)^i.val * I.eval t) ∧
        (∀ j : Fin n, j.castSucc = i → r j ≤ t ∧ (i ≠ 0 → r j < t)) ∧
        (∀ j : Fin n, j.succ = i → t ≤ r j ∧ (i ≠ Fin.last n → t < r j)) := by
    by_cases hi : i = 0 ∨ i = Fin.last n
    · refine ⟨z i, by rcases hi with rfl | rfl <;> assumption,
        fun _ => rfl, fun h => (h hi).elim, ?_, ?_⟩
      · rintro j rfl
        exact ⟨(hrz j).2, fun h => (Fin.castSucc_ne_last j (hi.resolve_left h)).elim⟩
      · rintro j rfl
        exact ⟨(hrz j).1, fun h => (Fin.succ_ne_zero j (hi.resolve_right h)).elim⟩
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last (not_or.mp hi).2
    obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero (not_or.mp hi).1
    obtain ⟨t, ht, he, hp⟩ := primitive_extremum hd (hrI j) (hrI k)
      (show z i ∈ Set.Icc (r j) (r k) from ⟨hj ▸ (hrz j).2, hk ▸ (hrz k).1⟩) (hs i hi)
    refine ⟨t, he, fun h => (hi h).elim, fun _ => hp, ?_, ?_⟩
    · intro j' hj'
      have : j' = j := Fin.castSucc_injective _ (hj'.trans hj.symm)
      exact this.symm ▸ ⟨ht.1.le, fun _ => ht.1⟩
    · intro k' hk'
      have : k' = k := Fin.succ_injective _ (hk'.trans hk)
      exact this.symm ▸ ⟨ht.2.le, fun _ => ht.2⟩
  choose x hx he hp hL hR using h
  refine ⟨x, Fin.strictAnti_iff_succ_lt.mpr ?_, he _ (.inl rfl), he _ (.inr rfl), hx, hp⟩
  intro j
  by_cases hj : j.castSucc = 0
  · by_cases hj' : j.succ = Fin.last n
    · rw [he _ (.inl hj), he _ (.inr hj')]
      exact Fin.strictAnti_iff_succ_lt.mp hz j
    exact ((hR _ j rfl).2 hj').trans_le (hL _ j rfl).1
  exact (hR _ j rfl).1.trans_lt ((hL _ j rfl).2 hj)

theorem monic_eq_nodal {x : Fin (n+1) → ℝ} (hx : Function.Injective x) (hm : H.Monic)
    (hd : H.natDegree = n+1) (hz : ∀ i, H.eval (x i) = 0) :
    H = Lagrange.nodal univ x := by
  have hdeg := degree_eq_natDegree hm.ne_zero
  rw [hd] at hdeg
  apply eq_of_degree_le_of_eval_index_eq univ hx.injOn
  · rw [hdeg, card_univ, Fintype.card_fin]
  · rw [hdeg, Lagrange.degree_nodal, card_univ, Fintype.card_fin]
  · rw [hm.leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
  · intro i hi
    rw [hz, Lagrange.eval_nodal_at_node hi]

theorem nodeDen_sign {x : Fin n → ℝ} (hx : StrictAnti x) (i : Fin n) :
    0 < (-1:ℝ)^i.val * nodeDen x i := by
  have he : (-1:ℝ)^i.val = ∏ j ∈ univ.erase i, (if j < i then (-1:ℝ) else 1) := by
    have hf : (univ.erase i).filter (· < i) = Iio i := by
      ext j
      simp [and_iff_right_of_imp (fun h : j < i => h.ne)]
    rw [prod_ite, prod_const, hf, Fin.card_Iio, prod_const_one, mul_one]
  rw [he, nodeDen, ← prod_mul_distrib]
  refine prod_pos fun j hj => ?_
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
  · rw [ite_eq_left h, neg_one_mul, neg_sub]
    exact sub_pos.mpr (hx h)
  rw [ite_eq_right h.not_gt, one_mul]
  exact sub_pos.mpr (hx h)

end FlatteningBorderRank.RealExample
