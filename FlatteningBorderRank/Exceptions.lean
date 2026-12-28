module

public import FlatteningBorderRank.Representation

/-! # Two independent directions per noncommuting axis -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d r : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [Field 𝕂]
local notation "Mat" => Matrix (Fin r) (Fin r) 𝕂

private theorem isolate_commutator {ι : Type} [Fintype ι]
    (A B : ι → Mat) (a b : ι → 𝕂) (c : 𝕂)
    (h : c • (1 : Mat) + ((∑ i, a i • A i) + ∑ i, b i • B i) = 0)
    (k : ι) (hne : ¬ Commute (A k) (B k))
    (ha : ∀ i, i ≠ k → Commute (A i) (B k)) (hb : ∀ i, i ≠ k → Commute (B i) (B k)) : a k = 0 := by
  let L := LinearMap.mulRight 𝕂 (B k) - LinearMap.mulLeft 𝕂 (B k)
  have hz (M : Mat) (hm : Commute M (B k)) : L M = 0 :=
    sub_eq_zero.mpr hm.eq
  have h' := congrArg (fun M => L M) h
  simp only [map_add, map_sum, map_smul, map_zero, hz _ (Commute.one_left _), smul_zero,
    zero_add] at h'
  have e₁ : (∑ i, a i • L (A i)) = a k • L (A k) := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    intro i _ hi
    rw [hz (A i) (ha i hi), smul_zero]
  have e₂ : (∑ i, b i • L (B i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = k
    · subst i
      rw [hz (B k) (Commute.refl _), smul_zero]
    · rw [hz (B i) (hb i hi), smul_zero]
  rw [e₁, e₂, add_zero] at h'
  exact (smul_eq_zero.mp h').resolve_right fun he => hne (sub_eq_zero.mp he)

theorem independent_pairs {ι : Type} [Fintype ι] (hr : 0 < r)
    (A B : ι → Mat) (hne : ∀ i, ¬ Commute (A i) (B i))
    (ha : ∀ i j, i ≠ j → Commute (A i) (A j))
    (hb : ∀ i j, i ≠ j → Commute (B i) (B j))
    (hab : ∀ i j, i ≠ j → Commute (A i) (B j)) :
    LinearIndependent 𝕂 (fun i : Option (ι ⊕ ι) => i.elim (1 : Mat) (Sum.elim A B)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro f h
  rw [Fintype.sum_option, Fintype.sum_sum_type] at h
  let a := fun i => f (some (Sum.inl i))
  let b := fun i => f (some (Sum.inr i))
  change f none • (1 : Mat) + ((∑ i, a i • A i) + ∑ i, b i • B i) = 0 at h
  have ea (k : ι) : a k = 0 :=
    isolate_commutator A B a b (f none) h k (hne k)
      (fun i hi => hab i k hi) (fun i hi => hb i k hi)
  have eb (k : ι) : b k = 0 :=
    isolate_commutator B A b a (f none) (by rw [add_comm (∑ i, b i • B i)]; exact h) k
      (fun hc => hne k hc.symm) (fun i hi => (hab k i hi.symm).symm) (fun i hi => ha i k hi)
  rintro (_ | (i | i))
  · simpa [ea, eb] using h
  · exact ea i
  · exact eb i

/-- An axis is exceptional only if two of its own local matrices fail to commute. -/
theorem separate_axes (hr : 0 < r) (G : Finset (Fin d))
    (M : (i : Fin d) → Fin (m i) → Mat)
    (hc : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → ∀ a b, Commute (M i a) (M j b))
    (W : Submodule 𝕂 Mat) (hw : Module.finrank 𝕂 W ≤ r) (h1 : (1 : Mat) ∈ W)
    (hm : ∀ i ∈ G, ∀ a, M i a ∈ W) :
    ∃ E : Finset (Fin d), E ⊆ G ∧ E.card ≤ (r - 1) / 2 ∧
      ∀ i ∈ G \ E, ∀ j ∈ G \ E, ∀ a b, Commute (M i a) (M j b) := by
  classical
  let E := G.filter fun i => ∃ a b, ¬ Commute (M i a) (M i b)
  have he : E ⊆ G := Finset.filter_subset _ _
  refine ⟨E, he, ?_, ?_⟩
  · choose a b hn using fun i : E => (Finset.mem_filter.mp i.property).2
    let A := fun i : E => M i.val (a i)
    let B := fun i : E => M i.val (b i)
    have ho (i j : E) (hi : i ≠ j) := hc _ (he i.property) _ (he j.property)
      (fun e => hi (Subtype.ext e))
    have hlin := independent_pairs hr A B hn
      (fun i j h => ho i j h _ _) (fun i j h => ho i j h _ _) (fun i j h => ho i j h _ _)
    have hl : Submodule.span 𝕂
        (Set.range (fun i : Option (↥E ⊕ ↥E) => i.elim (1 : Mat) (Sum.elim A B))) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨(_ | (i | i)), rfl⟩
      · exact h1
      · exact hm _ (he i.property) _
      · exact hm _ (he i.property) _
    have ht := (Submodule.finrank_mono hl).trans hw
    rw [finrank_span_eq_card hlin, Fintype.card_option, Fintype.card_sum,
      Fintype.card_coe] at ht
    omega
  · intro i hi j hj a b
    obtain ⟨hiG, hiE⟩ := Finset.mem_sdiff.mp hi
    by_cases h : i = j
    · subst j
      exact by_contra fun hn => hiE (Finset.mem_filter.mpr ⟨hiG, a, b, hn⟩)
    · exact hc i hiG j (Finset.mem_sdiff.mp hj).1 h a b

private theorem commute_span {S : Set Mat} (hc : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    {x y : Mat} (hx : x ∈ Submodule.span 𝕂 S) (hy : y ∈ Submodule.span 𝕂 S) :
    Commute x y := by
  induction hx using Submodule.span_induction with
  | zero => exact Commute.zero_left _
  | add _ _ _ _ h k => exact h.add_left k
  | smul a _ _ h => exact h.smul_left a
  | mem x h =>
    induction hy using Submodule.span_induction with
    | zero => exact Commute.zero_right _
    | add _ _ _ _ u v => exact u.add_right v
    | smul a _ _ u => exact u.smul_right a
    | mem y k => exact hc x h y k

/-- Remove one scalar direction, then choose a basis of the residual span.
Zero padding allows the same number of generators in every format. -/
theorem affine_generators {t : ℕ} (hr : 0 < r) (L : Finset (Fin d))
    (M : (i : Fin d) → Fin (m i) → Mat)
    (hc : ∀ i ∈ L, ∀ j ∈ L, ∀ a b, Commute (M i a) (M j b))
    (W : Submodule 𝕂 Mat) (hw : Module.finrank 𝕂 W ≤ t) (h1 : (1 : Mat) ∈ W)
    (hm : ∀ i ∈ L, ∀ a, M i a ∈ W) :
    ∃ (B : Fin (t - 1) → Mat) (c0 : ∀ i, Fin (m i) → 𝕂)
      (c : ∀ i, Fin (m i) → Fin (t - 1) → 𝕂), (∀ i j, Commute (B i) (B j)) ∧
      ∀ i ∈ L, ∀ a, M i a = c0 i a • (1 : Mat) + ∑ j, c i a j • B j := by
  classical
  let k : Fin r := ⟨0, hr⟩
  let c0 := fun i a => M i a k k
  let N := fun i a => M i a - c0 i a • (1 : Mat)
  let S : Set Mat := {x | ∃ i ∈ L, ∃ a, N i a = x}
  let V := Submodule.span 𝕂 S
  have hsub : V ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, a, rfl⟩
    exact W.sub_mem (hm i hi a) (W.smul_mem _ h1)
  have hdiag (x : Mat) (hx : x ∈ V) : x k k = 0 := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, _, a, rfl⟩ := h
      simp [N, c0]
    | zero => rfl
    | add _ _ _ _ hu hv => simp [hu, hv]
    | smul _ _ _ hu => simp [hu]
  have hsmall : Module.finrank 𝕂 V ≤ t - 1 := by
    have hlt : V < W := lt_of_le_of_ne hsub (fun e => by
      have hz := hdiag 1 (e.symm ▸ h1)
      simp at hz)
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hcomm : ∀ x ∈ S, ∀ y ∈ S, Commute x y := by
    rintro _ ⟨i, hi, a, rfl⟩ _ ⟨j, hj, b, rfl⟩
    exact ((hc i hi j hj a b).sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)
  let b := Module.finBasis 𝕂 V
  let B := fun j : Fin (t - 1) =>
    if h : j.val < Module.finrank 𝕂 V then (b ⟨j.val, h⟩).val else (0 : Mat)
  have hb (j) : B j ∈ V := by
    unfold B
    split
    · exact Subtype.property _
    · exact V.zero_mem
  have hgen : V ≤ Submodule.span 𝕂 (Set.range B) := by
    intro x hx
    let y : V := ⟨x, hx⟩
    have he : (∑ i, b.repr y i • (b i).val) = x := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg (fun z : V => z.val) (b.sum_repr y)
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨i.castLE hsmall, by simp [B]⟩
  have hrepr (i) (a : Fin (m i)) :
      ∃ c : Fin (t - 1) → 𝕂, i ∈ L → M i a = c0 i a • (1 : Mat) + ∑ j, c j • B j := by
    by_cases hi : i ∈ L
    · have hz : N i a ∈ V := Submodule.subset_span (show N i a ∈ S from ⟨i, hi, a, rfl⟩)
      obtain ⟨c, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).mp (hgen hz)
      exact ⟨c, fun _ => by rw [he]; exact (add_sub_cancel _ _).symm⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose c hrepr' using hrepr
  exact ⟨B, c0, c, fun i j => commute_span hcomm (hb i) (hb j),
    fun i hi a => hrepr' i a hi⟩

end FlatteningBorderRank
end
end
