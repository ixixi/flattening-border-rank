module

public import FlatteningBorderRank.Interpolation.Directions

/-! # Combining real or complex components at the total budget -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d r s : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [Field 𝕂]

theorem RankLE.add {X Y : Arr 𝕂 m} (h : RankLE r X) (h' : RankLE s Y) : RankLE (r+s) (X+Y) := by
  obtain ⟨n, hn, v, hv⟩ := h
  obtain ⟨l, hl, w, hw⟩ := h'
  let e := (Fintype.equivFin (Fin n ⊕ Fin l)).symm
  let u : (Fin n ⊕ Fin l) → (i : Fin d) → Fin (m i) → 𝕂 := Sum.elim v w
  refine ⟨_, by simpa only [Fintype.card_sum, Fintype.card_fin] using Nat.add_le_add hn hl,
    fun i => u (e i), fun a => ?_⟩
  rw [e.sum_comp (fun t => ∏ i, u t i (a i)), Fintype.sum_sum_type, Pi.add_apply, hv, hw]
  rfl

/-- Sum over an involution, charging either one fixed point or one entire pair.
Taking the identity involution gives the complex case. -/
theorem rank_orbits_by (C : ℕ → ℕ) (hC : ∀ a b, C a + C b ≤ C (a+b))
    {ι : Type} [Fintype ι] (s : ι → ℕ) (total : ∑ i, s i = r)
    (Y : ι → Arr 𝕂 m) (τ : ι → ι) (ht : Function.Involutive τ) (c : ℕ)
    (fixed : ∀ i, τ i = i → RankLE (c * C (s i)) (Y i))
    (paired : ∀ i, τ i ≠ i → s i + s (τ i) ≤ r →
      RankLE (c * C (s i + s (τ i))) (Y i + Y (τ i))) :
    RankLE (c * C r) (∑ i, Y i) := by
  classical
  have aux (S : Finset ι) (hs : ∀ i ∈ S, τ i ∈ S) :
      RankLE (c * C (∑ i ∈ S, s i)) (∑ i ∈ S, Y i) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact ⟨0, Nat.zero_le _, fun j => Fin.elim0 j, by simp⟩
      have hle : ∑ i ∈ S, s i ≤ r :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq total
      by_cases h : τ i = i
      · have hrest := ih (S.erase i) (Finset.erase_ssubset hi) (by
          intro j hj
          obtain ⟨hj', hm⟩ := Finset.mem_erase.mp hj
          exact Finset.mem_erase.mpr ⟨fun e => hj' (ht.injective (e.trans h.symm)), hs _ hm⟩)
        rw [← Finset.sum_erase_add _ _ hi] at hle
        rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ Y hi]
        refine (hrest.add (fixed i h)).mono ?_
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (hC _ _)
      · have ht' := Finset.mem_erase.mpr ⟨h, hs _ hi⟩
        have hrest := ih ((S.erase i).erase (τ i))
          ((Finset.erase_ssubset ht').trans (Finset.erase_ssubset hi)) (by
            intro j hj
            obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
            obtain ⟨hne', hm⟩ := Finset.mem_erase.mp hm
            exact Finset.mem_erase.mpr ⟨fun e => hne' (ht.injective e),
              Finset.mem_erase.mpr ⟨fun e => hne (ht.injective (e.trans (ht i).symm)), hs _ hm⟩⟩)
        have part {M : Type} [AddCommMonoid M] (f : ι → M) :
            ∑ j ∈ S, f j = ∑ j ∈ (S.erase i).erase (τ i), f j + (f i + f (τ i)) := by
          rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ ht', add_assoc,
            add_comm (f (τ i))]
        rw [part s] at hle
        rw [part s, part Y]
        refine (hrest.add (paired i h (by omega))).mono ?_
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (hC _ _)
  simpa only [total] using aux Finset.univ (fun _ _ => Finset.mem_univ _)

theorem rank_orbits {k : ℕ} (hk : 2 ≤ k) {ι : Type} [Fintype ι] (s : ι → ℕ) (total : ∑ i, s i = r)
    (Y : ι → Arr 𝕂 m) (τ : ι → ι) (ht : Function.Involutive τ) (c : ℕ)
    (fixed : ∀ i, τ i = i → RankLE (c * budget k (s i)) (Y i))
    (paired : ∀ i, τ i ≠ i → s i + s (τ i) ≤ r →
      RankLE (c * budget k (s i + s (τ i))) (Y i + Y (τ i))) :
    RankLE (c * budget k r) (∑ i, Y i) :=
  rank_orbits_by (budget k) (budget_superadd hk) s total Y τ ht c fixed paired

end FlatteningBorderRank
end
end
