module

public import FlatteningBorderRank.Algebra.GapCongruence

/-! # Stability of the square-free mixed moments -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

variable {d k : ℕ} {ι : Type*} {l : Filter ι} {s : ι → ℝ}
  {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ} {σ : ℝ}

/-- Approximate moment matching, with all node coordinates converging. -/
structure MomentCongr (l : Filter ι) (s : ι → ℝ)
    (b : ι → Fin k → ℝ) (x : ι → Fin k → Fin d → ℝ) (σ : ℝ) : Prop where
  node : ∀ j i, GapCongr l s (fun n => x n j i) (fun n => x n j i)
  low : ∀ S : Finset (Fin d), S.card < k →
    GapCongr l s (fun n => mixedMoment (b n) (x n) S) (fun _ => if S.card = k-1 then σ else 0)

namespace MomentCongr

theorem shift (h : MomentCongr l s b x σ) (hk : 0 < k)
    (S : Finset (Fin d)) (hS : S.card = k-1) (y : ι → Fin d → ℝ)
    (hy : ∀ i, GapCongr l s (fun n => y n i) (fun n => y n i)) :
    GapCongr l s (fun n => ∑ j, b n j * ∏ i ∈ S, (x n j i - y n i)) (fun _ => σ) := by
  have hp (T : Finset (Fin d)) := GapCongr.prod (S \ T) fun i _ => (GapCongr.const 0).sub (hy i)
  have ht := GapCongr.sum S.powerset fun T hT =>
    (h.low T (by have := card_le_card (mem_powerset.mp hT); omega)).mul (hp T)
  refine ht.congr (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · simp only [sub_eq_add_neg, zero_add, prod_add, mixedMoment, sum_mul, mul_assoc, mul_sum]
    rw [sum_comm]
  · dsimp only
    rw [sum_eq_single_of_mem S (mem_powerset_self _)]
    · simp [hS]
    · intro T hT hn
      have ht' := card_le_card (mem_powerset.mp hT)
      rw [ite_eq_right (show T.card ≠ k-1 from fun _ =>
        hn (eq_of_subset_of_card_le (mem_powerset.mp hT) (by omega))), zero_mul]

theorem isolate (h : MomentCongr l s b x σ) (j : Fin k) {f : Fin k → Fin d}
    (hf : Function.Injective f) :
    GapCongr l s (fun n => b n j * ∏ a ∈ univ.erase j, (x n j (f a) - x n a (f a)))
      (fun _ => σ) := by
  let : Nonempty (Fin k) := ⟨j⟩
  let y (n : ι) (i : Fin d) := x n (Function.invFun f i) i
  have hy (n : ι) (a : Fin k) : y n (f a) = x n a (f a) := by
    unfold y
    rw [Function.leftInverse_invFun hf a]
  have ht := h.shift (Nat.zero_lt_of_lt j.isLt) ((univ.erase j).image f)
    (by simp [card_image_of_injective _ hf]) y (fun i => h.node _ i)
  refine ht.congr (Eventually.of_forall fun n => ?_) .rfl
  simp only [prod_image hf.injOn, hy]
  rw [sum_eq_single_of_mem j (mem_univ j)]
  intro a _ hn
  rw [prod_eq_zero (mem_erase.mpr ⟨hn, mem_univ _⟩) (sub_self _), mul_zero]

/-- Cross-multiplication cancels the common product exactly. Only σ needs
to be nonzero in this step. -/
theorem difference [l.NeBot] (h : MomentCongr l s b x σ) (hs : σ ≠ 0) (hkd : k ≤ d)
    (j a : Fin k) (i r : Fin d) :
    GapCongr l s (fun n => x n j i - x n a i) (fun n => x n j r - x n a r) := by
  by_cases hja : j = a
  · subst a
    simpa only [sub_self] using (GapCongr.const (l := l) (s := s) 0)
  by_cases hir : i = r
  · subst r
    exact (h.node j i).sub (h.node a i)
  obtain ⟨f, hf, ha, hj⟩ := pair_assignment hkd hja hir
  let g := Equiv.swap i r ∘ f
  have hg : Function.Injective g := (Equiv.swap i r).injective.comp hf
  have hga : g a = r := by simp [g, ha]
  have he (n : ι) : (∏ p ∈ (univ.erase j).erase a, (x n j (g p) - x n p (g p))) =
      ∏ p ∈ (univ.erase j).erase a, (x n j (f p) - x n p (f p)) := by
    refine prod_congr rfl fun p hpm => ?_
    have h1 := hf.ne (mem_erase.mp hpm).1
    have h2 := hf.ne (mem_erase.mp (mem_erase.mp hpm).2).1
    rw [ha] at h1
    rw [hj] at h2
    simp only [g, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have ha' : a ∈ univ.erase j := mem_erase.mpr ⟨Ne.symm hja, mem_univ a⟩
  have hm := ((h.node j i).sub (h.node a i)).mul (h.isolate j hg)
  have hn := ((h.node j r).sub (h.node a r)).mul (h.isolate j hf)
  refine GapCongr.cancel (p := fun _ => σ) ?_ tendsto_const_nhds hs
  refine hm.symm.trans (hn.congr (Eventually.of_forall fun n => ?_) .rfl)
  dsimp only
  rw [← mul_prod_erase _ (fun p => x n j (f p) - x n p (f p)) ha',
    ← mul_prod_erase _ (fun p => x n j (g p) - x n p (g p)) ha', ha, hga, he]
  ring

/-- Center the first row exactly. Every row agrees with it to order s. -/
theorem centered [l.NeBot] (h : MomentCongr l s b x σ) (hs : σ ≠ 0)
    (hk : 0 < k) (hkd : k ≤ d)
    (hc : ∀ i, GapCongr l s (fun n => ∑ j, x n j i) (fun _ => 0)) :
    ∃ y : ι → Fin k → ℝ, (∀ n, ∑ j, y n j = 0) ∧
      ∀ j i, GapCongr l s (fun n => x n j i) (fun n => y n j) := by
  let r : Fin d := ⟨0, by omega⟩
  have hn : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  refine ⟨fun n j => x n j r - (∑ a, x n a r) / k, ?_, ?_⟩
  · intro n
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn, sub_self]
  intro j i
  have ht := (GapCongr.sum univ fun a _ => h.difference hs hkd j a i r).add (hc i)
  refine GapCongr.cancel (p := fun _ => (k : ℝ)) ?_ tendsto_const_nhds hn
  refine ht.congr (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  all_goals simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · ring
  · rw [sub_mul, div_mul_cancel₀ _ hn]
    ring

end MomentCongr
end FlatteningBorderRank.RealExample
end
end
