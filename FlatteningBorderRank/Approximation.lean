module

public import FlatteningBorderRank.Refinement
public import SimApprox.Main

/-! # Product counts for a common approximation supplied by SimApprox -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

/-- The rank guarantees describe the *same* tensor Y as the error estimate.
For real inputs only the border guarantee uses the complex embedding. -/
def ApproximationClaim {𝕂 : Type} [RCLike 𝕂] (φ : 𝕂 →+* ℂ) (r N : ℕ) (C : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ (X : Arr 𝕂 m), sqF X = 1 → ∀ (η : ℝ), 0 ≤ η → Cutwise r X η →
      ∃ Y : Arr 𝕂 m, AllCuts r Y ∧
        (sqF (X - Y)) ^ N ≤ C * (d : ℝ) ^ N * η ∧
        BorderRankLE (m := m) (K r) (fun a => φ (Y a)) ∧ RankLE (d * K r) Y ∧
        ((∀ i, m i ≤ 2) → BorderRankLE (m := m) (binaryK r) (fun a => φ (Y a)) ∧
          RankLE (d * binaryK r) Y) ∧
        BorderRankLE (m := m) (H r) (fun a => φ (Y a)) ∧ RankLE (d * H r) Y

/-- Apply the exact theorems to the common witness of SimApprox, with its
original constants shared by the two scalar fields. -/
theorem simultaneous_product_bounds (r : ℕ) (hr : 1 ≤ r) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 < C ∧
      ApproximationClaim Complex.ofRealHom r N C ∧
      ApproximationClaim (RingHom.id ℂ) r N C := by
  obtain ⟨N, C, hp, hc, hR, hC⟩ := SimApprox.main_real_complex r hr
  refine ⟨N, C, hp, hc, ?_, ?_⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Y, hy, he⟩ := hR d hd m hm X hx η hη h
    have hd' : 0 < d := by omega
    exact ⟨Y, hy, he, border_complexified hr hd' hy, ordinary_real hr hd' hy,
      fun hb => binary_real hr hd' hb hy, real_H hr hd' hy⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Y, hy, he⟩ := hC d hd m hm X hx η hη h
    have hd' : 0 < d := by omega
    exact ⟨Y, hy, he, border_complex hr hd' hy, ordinary_complex hr hd' hy,
      fun hb => binary_complex hr hd' hb hy, complex_H hr hd' hy⟩

/-- One common witness satisfies both general bounds and every refinement
applicable to its singleton ranks. In particular, an ambient dimension cap
is sufficient by singleton_le_dim. -/
def SharpApproximationClaim {𝕂 : Type} [RCLike 𝕂] (φ : 𝕂 →+* ℂ) (r N : ℕ) (C : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ (X : Arr 𝕂 m), sqF X = 1 → ∀ (η : ℝ), 0 ≤ η → Cutwise r X η →
      ∃ Y : Arr 𝕂 m, AllCuts r Y ∧
        (sqF (X - Y)) ^ N ≤ C * (d : ℝ) ^ N * η ∧
        BorderRankLE (m := m) (sharpK r) (fun a => φ (Y a)) ∧ RankLE (d * sharpK r) Y ∧
        ∀ l, 1 ≤ l → (∀ i, (flat {i} Y).rank ≤ l) →
          BorderRankLE (m := m) (localK l r) (fun a => φ (Y a)) ∧
          RankLE (d * localK l r) Y ∧ RankLE (l ^ (d-1)) Y ∧
          (2 ≤ l → RankLE (orderK l r d) Y)

theorem sharp_simultaneous_product_bounds (r : ℕ) (hr : 1 ≤ r) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 < C ∧
      SharpApproximationClaim Complex.ofRealHom r N C ∧
      SharpApproximationClaim (RingHom.id ℂ) r N C := by
  obtain ⟨N, C, hp, hc, hR, hC⟩ := SimApprox.main_real_complex r hr
  refine ⟨N, C, hp, hc, ?_, ?_⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Y, hy, he⟩ := hR d hd m hm X hx η hη h
    have hd' : 0 < d := by omega
    obtain ⟨hb,ho⟩ := sharp_real hr hd' hy
    refine ⟨Y, hy, he, hb, ho, fun l hl hs => ?_⟩
    obtain ⟨hb',ho'⟩ := local_real hr hd' hy hl hs
    exact ⟨hb', ho', support_rank hd' hy hs, fun h₂ => order_real hd' hy h₂ hs⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Y, hy, he⟩ := hC d hd m hm X hx η hη h
    have hd' : 0 < d := by omega
    obtain ⟨hb,ho⟩ := sharp_complex hr hd' hy
    refine ⟨Y, hy, he, hb, ho, fun l hl hs => ?_⟩
    obtain ⟨hb',ho'⟩ := local_complex hr hd' hy hl hs
    exact ⟨hb', ho', support_rank hd' hy hs, fun h₂ => order_complex hd' hy h₂ hs⟩

/-- One product of local maps, chosen from X alone, fixes X and contracts
distances. At each site its outputs lie in the actual local support of X. -/
theorem support_projection {𝕂 : Type} [RCLike 𝕂] {d : ℕ} {m : Fin d → ℕ}
    (X : Arr 𝕂 m) :
    ∃ A : (i : Fin d) → Matrix (Fin (m i)) (Fin (m i)) 𝕂,
      mapAxes A X = X ∧
      (∀ U V : Arr 𝕂 m, sqF (mapAxes A U - mapAxes A V) ≤ sqF (U - V)) ∧
      ∀ (Y : Arr 𝕂 m) (i : Fin d), LinearMap.range (flat {i} (mapAxes A Y)).mulVecLin ≤
        LinearMap.range (flat {i} X).mulVecLin := by
  have part (S : Finset (Fin d)) :
      ∃ A : (i : Fin d) → Matrix (Fin (m i)) (Fin (m i)) 𝕂,
        mapAxes A X = X ∧
        (∀ U V : Arr 𝕂 m, sqF (mapAxes A U - mapAxes A V) ≤ sqF (U - V)) ∧
        ∀ i ∈ S, (A i).rank ≤ (flat {i} X).rank := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1, mapAxes_one X, by simp [mapAxes_one], by simp⟩
    | @insert i S _ ih =>
      obtain ⟨A, haf, hac, ha⟩ := ih
      -- Only the witness on i is used when the set of axes is {i}.
      let η : Fin d → ℝ := fun j => if j = i then 0 else sqF X
      have hw (j : Fin d) : ∃ Z : Arr 𝕂 m, (flat {j} Z).rank ≤ (flat {i} X).rank ∧
          sqF (X - Z) ≤ η j := by
        by_cases h : j = i
        · subst j
          exact ⟨X, le_rfl, by simp [η, sqF]⟩
        · refine ⟨0, ?_, by simp [η, h]⟩
          have hz : flat {j} (0 : Arr 𝕂 m) = 0 := by ext; rfl
          simp [hz]
      obtain ⟨B, hb, he, hbc⟩ := project_axes_contractive η hw {i}
      have hbf : mapAxes B X = X := by
        simp only [Finset.sum_singleton, η, ite_true] at he
        exact (sub_eq_zero.mp ((sqF_eq_zero _).mp (he.antisymm (sqF_nonneg _)))).symm
      refine ⟨fun j => B j * A j, by rw [mapAxes_mul, haf, hbf], ?_, ?_⟩
      · intro U V
        rw [mapAxes_mul, mapAxes_mul]
        exact (hbc _ _).trans (hac U V)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (Matrix.rank_mul_le_left _ _).trans (hb _ (Finset.mem_singleton_self _))
        · exact (Matrix.rank_mul_le_right _ _).trans (ha _ hj)
  obtain ⟨A, hf, hc, ha⟩ := part Finset.univ
  refine ⟨A, hf, hc, fun Y i => ?_⟩
  have him (Z : Arr 𝕂 m) : LinearMap.range (flat {i} (mapAxes A Z)).mulVecLin ≤
      LinearMap.range (blockMap A {i}).mulVecLin := by
    rw [flat_mapAxes, Matrix.mul_assoc, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hx := him X
  rw [hf] at hx
  apply (him Y).trans
  apply le_of_eq
  symm
  apply Submodule.eq_of_le_of_finrank_le hx
  rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
  exact (rank_singleton_blockMap A i).trans (ha i (Finset.mem_univ _))

/-- Postprocess any approximate tensor. Every cut rank can only decrease,
and every singleton rank is also controlled by the corresponding input rank. -/
theorem project_approximant {𝕂 : Type} [RCLike 𝕂] {d : ℕ} {m : Fin d → ℕ}
    (X Z : Arr 𝕂 m) :
    ∃ Y : Arr 𝕂 m, sqF (X - Y) ≤ sqF (X - Z) ∧
      (∀ S, (flat S Y).rank ≤ (flat S Z).rank) ∧
      (∀ i, LinearMap.range (flat {i} Y).mulVecLin ≤ LinearMap.range (flat {i} X).mulVecLin) ∧
      ∀ i, (flat {i} Y).rank ≤ (flat {i} X).rank := by
  obtain ⟨A, hf, hc, hs⟩ := support_projection X
  refine ⟨mapAxes A Z, ?_, fun S => rank_flat_mapAxes A S Z, hs Z, fun i => ?_⟩
  · simpa only [hf] using hc X Z
  · simpa only [Matrix.finrank_range_mulVecLin] using Submodule.finrank_mono (hs Z i)

/-- The common approximant can be chosen inside the input supports.
Choose the local cap after this tensor has been fixed, using either tensor. -/
def SupportedApproximationClaim {𝕂 : Type} [RCLike 𝕂] (φ : 𝕂 →+* ℂ)
    (r N : ℕ) (C : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ (X : Arr 𝕂 m), sqF X = 1 → ∀ (η : ℝ), 0 ≤ η → Cutwise r X η →
      ∃ Y : Arr 𝕂 m, AllCuts r Y ∧
        (sqF (X - Y)) ^ N ≤ C * (d : ℝ) ^ N * η ∧
        (∀ i, LinearMap.range (flat {i} Y).mulVecLin ≤ LinearMap.range (flat {i} X).mulVecLin) ∧
        (∀ i, (flat {i} Y).rank ≤ (flat {i} X).rank) ∧
        BorderRankLE (m := m) (sharpK r) (fun a => φ (Y a)) ∧ RankLE (d * sharpK r) Y ∧
        ∀ l, 1 ≤ l → ((∀ i, (flat {i} X).rank ≤ l) ∨ (∀ i, (flat {i} Y).rank ≤ l)) →
          BorderRankLE (m := m) (localK l r) (fun a => φ (Y a)) ∧
          RankLE (d * localK l r) Y ∧ RankLE (l ^ (d-1)) Y ∧
          (2 ≤ l → RankLE (orderK l r d) Y)

theorem supported_simultaneous_product_bounds (r : ℕ) (hr : 1 ≤ r) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 < C ∧
      SupportedApproximationClaim Complex.ofRealHom r N C ∧
      SupportedApproximationClaim (RingHom.id ℂ) r N C := by
  obtain ⟨N, C, hp, hc, hR, hC⟩ := SimApprox.main_real_complex r hr
  refine ⟨N, C, hp, hc, ?_, ?_⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Z, hz, he⟩ := hR d hd m hm X hx η hη h
    obtain ⟨Y, he', hy, hs, hi⟩ := project_approximant X Z
    have hrank : AllCuts r Y := fun S => (hy S).trans (hz S)
    have hd' : 0 < d := by omega
    obtain ⟨hb,ho⟩ := sharp_real hr hd' hrank
    refine ⟨Y, hrank, (pow_le_pow_left₀ (sqF_nonneg _) he' N).trans he, hs, hi, hb, ho,
      fun l hl hcap => ?_⟩
    have hlY := hcap.elim (fun h i => (hi i).trans (h i)) id
    obtain ⟨hb',ho'⟩ := local_real hr hd' hrank hl hlY
    exact ⟨hb', ho', support_rank hd' hrank hlY, fun h₂ => order_real hd' hrank h₂ hlY⟩
  · intro d hd m hm X hx η hη h
    obtain ⟨Z, hz, he⟩ := hC d hd m hm X hx η hη h
    obtain ⟨Y, he', hy, hs, hi⟩ := project_approximant X Z
    have hrank : AllCuts r Y := fun S => (hy S).trans (hz S)
    have hd' : 0 < d := by omega
    obtain ⟨hb,ho⟩ := sharp_complex hr hd' hrank
    refine ⟨Y, hrank, (pow_le_pow_left₀ (sqF_nonneg _) he' N).trans he, hs, hi, hb, ho,
      fun l hl hcap => ?_⟩
    have hlY := hcap.elim (fun h i => (hi i).trans (h i)) id
    obtain ⟨hb',ho'⟩ := local_complex hr hd' hrank hl hlY
    exact ⟨hb', ho', support_rank hd' hrank hlY, fun h₂ => order_complex hd' hrank h₂ hlY⟩

end FlatteningBorderRank
end
end
