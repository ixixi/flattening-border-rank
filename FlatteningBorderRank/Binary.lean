module

public import FlatteningBorderRank.Main
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Smaller bounds when each local dimension is at most two -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d r : ℕ} {m : Fin d → ℕ}

namespace Pivot

variable {𝕂 : Type} [NontriviallyNormedField 𝕂] {X : Arr 𝕂 m} (p : Pivot X r)

/-- Evaluating the site matrices at the original probe gives the identity. -/
theorem site_sum (i : Fin d) (hi : i ∈ p.G) :
    ∑ b, p.w i b • p.site i b = 1 := by
  have hnot := Finset.mem_compl.mp hi
  simp only [Finset.mem_union, not_or] at hnot
  rw [← p.F_base]
  simp only [site, F, ← Matrix.smul_mul, ← Finset.sum_mul]
  apply congrArg (· * p.base⁻¹)
  ext j k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, panel, Matrix.of_apply,
    slice, evalAt, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let u := fun (z : Probe 𝕂 m) t => mix p.P (pt (p.u j)) (mix p.Q (pt (p.v k)) z) t (a t)
  have ht (b : Fin (m i)) :
      let z := Function.update p.w i (fun c => if b = c then 1 else 0)
      ∏ t, u z t = (if b = a i then 1 else 0) * ∏ t ∈ Finset.univ.erase i, u p.w t := by
    intro z
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    apply congrArg₂ (· * ·)
    · simp [u, mix, z, hnot]
    · refine Finset.prod_congr rfl fun t ht => ?_
      simp [u, mix, z, Function.update_of_ne (Finset.mem_erase.mp ht).1]
  change ∑ b, p.w i b * ((∏ t, u _ t) * X a) = (∏ t, u p.w t) * X a
  dsimp only at ht
  simp_rw [ht]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp [u, mix, hnot, ite_mul, mul_ite, mul_assoc]

private theorem commute_identity {A B : Matrix (Fin r) (Fin r) 𝕂} {x y : 𝕂}
    (hr : 0 < r) (he : x • A + y • B = 1) : Commute A B := by
  by_cases hx : x = 0
  · rw [hx, zero_smul, zero_add] at he
    have hy : y ≠ 0 := by
      intro hy
      rw [hy, zero_smul] at he
      have : (0 : 𝕂) = 1 := by
        simpa using congrArg (fun M => M (⟨0,hr⟩ : Fin r) (⟨0,hr⟩ : Fin r)) he
      exact zero_ne_one this
    have h := (Commute.one_right A).smul_right y⁻¹
    rwa [← he, inv_smul_smul₀ hy] at h
  have h := ((Commute.one_left B).sub_left ((Commute.refl B).smul_left y)).smul_left x⁻¹
  rwa [← he, add_sub_cancel_right, inv_smul_smul₀ hx] at h

theorem site_binary_commute (hr : 0 < r) (i : Fin d) (hi : i ∈ p.G)
    (hm : m i ≤ 2) (b c : Fin (m i)) : Commute (p.site i b) (p.site i c) := by
  by_cases h : b = c
  · rw [h]
  have hu : (Finset.univ : Finset (Fin (m i))) = {b,c} := by
    ext x
    simp
    omega
  have ht := p.site_sum i hi
  rw [hu, Finset.sum_pair h] at ht
  exact commute_identity hr ht

include p in
theorem binary_presentation (hX : AllCuts r X) (hr : 2 ≤ r) (hm : ∀ i, m i ≤ 2) :
    ∃ q : Presentation r X, q.K.card ≤ 2 * (r-1) := by
  have hr' : 0 < r := by omega
  obtain ⟨W, hw, hmem⟩ := p.F_space hX
  have h1 : (1 : Matrix (Fin r) (Fin r) 𝕂) ∈ W := p.F_base ▸ hmem p.w
  have hc (i) (hi : i ∈ p.G) (j) (hj : j ∈ p.G) (b c) : Commute (p.site i b) (p.site j c) := by
    by_cases h : i = j
    · subst j
      exact p.site_binary_commute hr' i hi (hm i) b c
    exact p.site_commute hX hr' i hi j hj h b c
  obtain ⟨B, c0, c, hB, hM⟩ := affine_generators hr' p.G p.site hc W hw h1 (fun _ _ _ => hmem _)
  let S := p.P ∪ p.Q
  have hS : S.Nonempty := (p.P_nonempty hr).mono Finset.subset_union_left
  have hs : S.card ≤ 2 * (r - 1) := by
    have h₁ := Finset.card_union_le p.P p.Q
    have h₂ := p.hP
    have h₃ := p.hQ
    unfold S
    omega
  obtain ⟨ℓ, hℓ⟩ := p.separate_readout hX hr' (Finset.empty_subset _) S (by simp [S])
  refine ⟨⟨hr, hr, S, hS, by omega, fun i => (hm i).trans hr, B, hB, c0, c, ℓ, fun a => ?_⟩, hs⟩
  rw [hℓ a]
  apply congrArg (ℓ _)
  exact p.F_product hX a (show Sᶜ ⊆ p.G from le_rfl) _ (fun i hi => hM i hi (a i)) _

end Pivot

theorem binary_reduction {𝕂 : Type} [RCLike 𝕂] {X : Arr 𝕂 m} (hd : 0 < d)
    (hm : ∀ i, m i ≤ 2) (h : AllCuts r X) :
    RankLE 1 X ∨ ∃ (s : ℕ) (q : Presentation s X), s ≤ r ∧ q.K.card ≤ 2 * (s-1) := by
  obtain ⟨P, _, hP⟩ := Finset.exists_max_image Finset.univ
    (fun S => (flat S X).rank) Finset.univ_nonempty
  let s := (flat P X).rank
  have hs : AllCuts s X := fun S => hP S (Finset.mem_univ _)
  by_cases hsmall : s ≤ 1
  · exact .inl (rank_one_of_allCuts hd (fun S => (hs S).trans hsmall))
  obtain ⟨p⟩ := exists_pivot (by omega : 0 < s) (show s ≤ (flat P X).rank from le_rfl)
  obtain ⟨q, hq⟩ := p.binary_presentation hs (by omega) hm
  exact .inr ⟨s, q, h P, hq⟩

theorem binaryK_pos (hr : 1 ≤ r) : 1 ≤ binaryK r := binaryK_one ▸ binaryK_mono hr

/-- The binary bound is at most exponential in the cut-rank cap. -/
theorem binaryK_exponential (r : ℕ) : binaryK r ≤ 16 ^ (r - 1) := by
  unfold binaryK
  calc
    _ ≤ 2 ^ (2 * (r - 1)) * 2 ^ (2 * (r - 1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) (Nat.choose_le_two_pow _ _)
    _ = 16 ^ (r - 1) := by rw [pow_mul, ← mul_pow, show (2:ℕ)^2 * 2^2 = 16 by decide]

theorem binary_complex {X : Arr ℂ m} (hr : 1 ≤ r) (hd : 0 < d)
    (hm : ∀ i, m i ≤ 2) (h : AllCuts r X) :
    BorderRankLE (binaryK r) X ∧ RankLE (d * binaryK r) X := by
  rcases binary_reduction hd hm h with h | ⟨s, p, hs, hk⟩
  · exact ⟨(h.mono (binaryK_pos hr)).border, h.mono (Nat.mul_pos hd (binaryK_pos hr))⟩
  have hcost := (p.binaryCost hk).trans (binaryK_mono hs)
  exact ⟨(p.border hm).mono hcost, (p.ordinaryComplex hm).mono (p.ordinaryCost hcost)⟩

theorem binary_real {X : Arr ℝ m} (hr : 1 ≤ r) (hd : 0 < d)
    (hm : ∀ i, m i ≤ 2) (h : AllCuts r X) :
    BorderRankLE (m := m) (binaryK r) (fun a => (X a : ℂ)) ∧ RankLE (d * binaryK r) X := by
  refine ⟨(binary_complex hr hd hm (allCuts_complexify h)).1, ?_⟩
  rcases binary_reduction hd hm h with h | ⟨s, p, hs, hk⟩
  · exact h.mono (Nat.mul_pos hd (binaryK_pos hr))
  exact (p.ordinaryReal hm).mono (p.ordinaryCost ((p.binaryCost hk).trans (binaryK_mono hs)))

theorem bound_values :
    (K 2, K 3, K 4, K 5) = (4, 486, 81920, 136718750) ∧
    (binaryK 2, binaryK 3, binaryK 4, binaryK 5) = (4, 48, 640, 8960) ∧
    (J 2, J 3, J 4, J 5) = (8, 1458, 327680, 683593750) := by decide

end FlatteningBorderRank
end
end
