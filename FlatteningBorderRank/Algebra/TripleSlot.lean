module

public import FlatteningBorderRank.Algebra.TripleCut

/-! # A quantitative exceptional slot lemma, uniform in the order -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset

variable {d : ℕ} {w : Fin 3 → ℝ} {v : Fin 3 → Fin d → Circle} {r : ℝ}

theorem tripleDot_union (x y : Fin d → Circle) {S T : Finset (Fin d)} (h : Disjoint S T) :
    1 - tripleDot x y (S ∪ T) ^ 2 ≤ (1 - tripleDot x y S ^ 2) + (1 - tripleDot x y T ^ 2) := by
  have hn (s : Finset (Fin d)) : 0 ≤ 1 - tripleDot x y s ^ 2 := by
    have h := tripleDot_le x y s
    nlinarith [sq_abs (tripleDot x y s), abs_nonneg (tripleDot x y s)]
  have he : tripleDot x y (S ∪ T) = tripleDot x y S * tripleDot x y T := prod_union h
  rw [he]
  linarith only [mul_nonneg (hn S) (hn T)]

/-- A minimal set meeting the threshold has just one slot. -/
theorem tripleSingleton (x y z : Fin d → Circle) (hr : 0 < r)
    (ha : 3*r^2 ≤ 1 - tripleDot x y univ ^ 2)
    (hb : 3*r^2 ≤ 1 - tripleDot x z univ ^ 2)
    (hc : ∀ S : Finset (Fin d), r^2 ≤ 1 - tripleDot x y S ^ 2 →
      1 - tripleDot x z Sᶜ ^ 2 < r^2) :
    ∃ i, r^2 ≤ 1 - tripleDot x y {i} ^ 2 := by
  let a (s : Finset (Fin d)) := 1 - tripleDot x y s ^ 2
  let b (s : Finset (Fin d)) := 1 - tripleDot x z s ^ 2
  have hr' := sq_pos_of_pos hr
  have hh : ∀ S, a S < r^2 → b S < r^2 := by
    intro S hs
    have h := tripleDot_union x y (disjoint_compl_right (a := S))
    rw [show S ∪ Sᶜ = univ from sup_compl_eq_top] at h
    simpa [b] using hc Sᶜ (by unfold a at hs; change _ ≤ _ + _ at h; linarith)
  let B := univ.filter (fun s => r^2 ≤ a s)
  have hB : univ ∈ B := mem_filter.mpr ⟨mem_univ _, by unfold a; linarith⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image B Finset.card ⟨_,hB⟩
  have ht := (mem_filter.mp hS).2
  have hl : S.Nonempty := by
    by_contra! he
    simp [he, a, tripleDot] at ht
    linarith
  obtain ⟨i,hi⟩ := hl
  by_contra! hf
  have h₁ := hh {i} (hf i)
  have h₂ : b (S.erase i) < r^2 := hh _ (by
    by_contra! h
    exact not_le.mpr (card_erase_lt_of_mem hi)
      (hmin _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have h₃ := hc S ht
  have e := tripleDot_union x z (disjoint_singleton_left.mpr (notMem_erase i S))
  rw [singleton_union, insert_erase hi] at e
  have h := tripleDot_union x z (disjoint_compl_right (a := S))
  rw [show S ∪ Sᶜ = univ from sup_compl_eq_top] at h
  unfold b at h₁ h₂
  linarith only [h, e, h₁, h₂, h₃, hb]

theorem tripleSlot (hr : 0 < r) (hr' : r ≤ 1/4)
    (he : sqF (weightedSum w v) ≤ (r^6)^2) (hw : ∀ j, |w j| ≤ 1)
    (hs : 2+2*r ≤ ∑ j, |w j|) :
    ∃ i : Fin d, ∀ j : Fin 3, 1 - tripleDot (v 2) (v j) {i}ᶜ ^ 2 < r^2 := by
  have cut (j k : Fin 3) (hj : j ≠ 2) (hk : k ≠ 2) (hjk : j ≠ k)
      (S : Finset (Fin d)) (hS : r^2 ≤ 1 - tripleDot (v j) (v k) S ^ 2) :
      1 - tripleDot (v 2) (v j) Sᶜ ^ 2 < r^2 := by
    have hj' : 2*r ≤ |w j| := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hs
      have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
      have hj0 : j = 0 ∨ j = 1 := by omega
      rcases hj0 with rfl|rfl <;> norm_num at hs ⊢ <;> linarith
    rw [tripleDot_comm]
    by_contra! ht
    have h := tripleCut (by positivity) he S k j 2 hjk.symm hj hk
    have hl : 2*r*r^2*r^2 ≤ 4*r^6 := by
      apply le_trans _ h
      exact mul_le_mul (mul_le_mul hj' hS (sq_nonneg _) (abs_nonneg _)) ht (sq_nonneg _)
        (mul_nonneg (abs_nonneg _) ((sq_nonneg _).trans hS))
    linarith only [hl, mul_le_mul_of_nonneg_right hr' (pow_nonneg hr.le 5), pow_pos hr 5]
  obtain ⟨i,hi⟩ := tripleSingleton (v 0) (v 1) (v 2) hr
    (tripleDot_sep hr hr' he hw hs 0 1 2 (by decide) (by decide) (by decide))
    (tripleDot_sep hr hr' he hw hs 0 2 1 (by decide) (by decide) (by decide))
    (fun S h => by
      rw [tripleDot_comm (v 0) (v 2)]
      exact cut 0 1 (by decide) (by decide) (by decide) S h)
  refine ⟨i, fun j => ?_⟩
  fin_cases j
  · exact cut 0 1 (by decide) (by decide) (by decide) _ hi
  · rw [tripleDot_comm] at hi
    exact cut 1 0 (by decide) (by decide) (by decide) _ hi
  · simpa using sq_pos_of_pos hr

end FlatteningBorderRank.RealExample
