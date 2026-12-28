module

public import FlatteningBorderRank.Algebra.GapCenter
public import FlatteningBorderRank.Algebra.GapNodes

/-! # Rigidity of centered mixed moments -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

variable {d k : ℕ} {b : Fin k → ℝ} {x : Fin k → Fin d → ℝ} {σ : ℝ}

/-- The leading square-free moments of a decomposition in the limit. -/
def Matches (b : Fin k → ℝ) (x : Fin k → Fin d → ℝ) (σ : ℝ) : Prop :=
  ∀ S : Finset (Fin d), S.card < k →
    mixedMoment b x S = if S.card = k-1 then σ else 0

theorem Matches.shift (h : Matches b x σ) (hk : 0 < k)
    (S : Finset (Fin d)) (hS : S.card = k-1) (y : Fin d → ℝ) :
    (∑ j, b j * ∏ i ∈ S, (x j i - y i)) = σ := by
  simp only [sub_eq_add_neg, prod_add, mul_sum]
  rw [sum_comm]
  have he (T : Finset (Fin d)) :
      (∑ j, b j * ((∏ i ∈ T, x j i) * ∏ i ∈ S \ T, -y i)) =
        mixedMoment b x T * ∏ i ∈ S \ T, -y i := by
    simp only [mixedMoment, sum_mul, mul_assoc]
  simp only [he]
  rw [sum_eq_single_of_mem S (mem_powerset_self _)]
  · rw [h S (by omega), ite_eq_left hS]; simp
  · intro T hT hn
    have ht := card_le_card (mem_powerset.mp hT)
    rw [h T (by omega), ite_eq_right (show T.card ≠ k-1 from fun e =>
      hn (eq_of_subset_of_card_le (mem_powerset.mp hT) (by omega))), zero_mul]

/-- Assigning the discarded terms to distinct slots leaves an arbitrary
one of the weights times a product of differences. -/
theorem Matches.isolate (h : Matches b x σ) (j : Fin k) {f : Fin k → Fin d}
    (hf : Function.Injective f) :
    b j * (∏ l ∈ univ.erase j, (x j (f l) - x l (f l))) = σ := by
  let : Nonempty (Fin k) := ⟨j⟩
  let y (i : Fin d) := x (Function.invFun f i) i
  have hy (l : Fin k) : y (f l) = x l (f l) := by
    unfold y
    rw [Function.leftInverse_invFun hf l]
  have ht := h.shift (Nat.zero_lt_of_lt j.isLt) ((univ.erase j).image f)
    (by simp [card_image_of_injective _ hf]) y
  simp only [prod_image hf.injOn, hy] at ht
  rw [sum_eq_single_of_mem j (mem_univ j)] at ht
  · exact ht
  · intro l _ hn
    rw [prod_eq_zero (mem_erase.mpr ⟨hn, mem_univ _⟩) (sub_self _), mul_zero]

theorem pair_assignment (hkd : k ≤ d) {j l : Fin k} (hjl : j ≠ l)
    {i r : Fin d} (hir : i ≠ r) :
    ∃ f : Fin k → Fin d, Function.Injective f ∧ f l = i ∧ f j = r := by
  let g := Equiv.swap (Fin.castLE hkd l) i ∘ Fin.castLE hkd
  have hg := (Equiv.swap (Fin.castLE hkd l) i).injective.comp (Fin.castLE_injective hkd)
  have hi : g l = i := Equiv.swap_apply_left _ _
  have hne : i ≠ g j := hi ▸ hg.ne hjl.symm
  exact ⟨Equiv.swap (g j) r ∘ g, (Equiv.swap (g j) r).injective.comp hg,
    by rw [Function.comp_apply, hi, Equiv.swap_apply_of_ne_of_ne hne hir],
    Equiv.swap_apply_left _ _⟩

theorem Matches.difference (h : Matches b x σ) (hs : σ ≠ 0) (hkd : k ≤ d)
    (j l : Fin k) (i r : Fin d) : x j i - x l i = x j r - x l r := by
  by_cases hjl : j = l
  · simp [hjl]
  by_cases hir : i = r
  · rw [hir]
  obtain ⟨f, hf, hl, hj⟩ := pair_assignment hkd hjl hir
  let g := Equiv.swap i r ∘ f
  have hg : Function.Injective g := (Equiv.swap i r).injective.comp hf
  have hgl : g l = r := by simp [g, hl]
  have he : (∏ s ∈ (univ.erase j).erase l, (x j (g s) - x s (g s))) =
      ∏ s ∈ (univ.erase j).erase l, (x j (f s) - x s (f s)) := by
    refine prod_congr rfl fun s hsm => ?_
    have h1 := hf.ne (mem_erase.mp hsm).1
    have h2 := hf.ne (mem_erase.mp (mem_erase.mp hsm).2).1
    rw [hl] at h1
    rw [hj] at h2
    simp only [g, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hl' : l ∈ univ.erase j := mem_erase.mpr ⟨Ne.symm hjl, mem_univ l⟩
  have hm := h.isolate j hf
  have hn := h.isolate j hg
  rw [← mul_prod_erase _ _ hl', hl, ← mul_assoc, mul_right_comm] at hm
  rw [← mul_prod_erase _ _ hl', hgl, he, ← mul_assoc, mul_right_comm] at hn
  exact mul_left_cancel₀ (left_ne_zero_of_mul (hm.trans_ne hs)) (hm.trans hn.symm)

theorem Matches.nodes (h : Matches b x σ) (hs : |σ| = 1) (hk : 0 < k) (hkd : k ≤ d)
    (hc : ∀ i, ∑ j, x j i = 0) (hb : ∀ j, |b j| ≤ 1) :
    ∃ y : Fin k → ℝ, (∑ j, y j = 0) ∧ (∀ j, 1 ≤ |nodeDen y j|) ∧
      (∀ j i, x j i = y j) ∧ (∀ j, b j = σ * (nodeDen y j)⁻¹) := by
  let r : Fin d := ⟨0, by omega⟩
  let y j := x j r
  have hs' : σ ≠ 0 := abs_ne_zero.mp (hs.trans_ne one_ne_zero)
  have he (j i) : x j i = y j := by
    have hsum := sum_congr (s₁ := univ) rfl (fun l _ => h.difference hs' hkd j l i r)
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc,
      sub_zero] at hsum
    exact mul_left_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr hk).ne' hsum
  have hp (j) : b j * nodeDen y j = σ := by
    simpa only [nodeDen, he] using h.isolate j (Fin.castLE_injective hkd)
  refine ⟨y, hc r, ?_, he, ?_⟩
  · intro j
    rw [← hs, ← hp j, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb j)
  · intro j
    have hn := right_ne_zero_of_mul ((hp j).trans_ne hs')
    rw [← div_eq_mul_inv, eq_div_iff hn, hp]

end FlatteningBorderRank.RealExample
end
end
