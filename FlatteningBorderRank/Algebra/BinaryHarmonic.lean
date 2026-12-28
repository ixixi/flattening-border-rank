module

public import FlatteningBorderRank.Algebra.GapBasic
public import FlatteningBorderRank.Algebra.BinaryForm

/-! # Real binary harmonic tensors in the coordinate basis -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d : ℕ}

/-- Trace-free means that in any two slots the two equal-index entries
sum to zero, with every index in the remaining slots held fixed. -/
def BinaryHarmonic (Y : Arr ℝ (format d)) : Prop :=
  Symmetric Y ∧ ∀ (S : Finset (Fin d)) (i j : Fin d), i ∉ S → j ∉ S → i ≠ j →
    Y (gapWord S) + Y (gapWord (insert i (insert j S))) = 0

theorem harmonic_entry (c : ℂ) (S : Finset (Fin d)) :
    T d c (gapWord S) = (c * Complex.I ^ S.card).re := by
  simpa [rot_one,gapWord_weight] using rot_T (fun _ : Fin d => 1) c (gapWord S)

theorem harmonic_T (d : ℕ) (c : ℂ) : BinaryHarmonic (T d c) := by
  refine ⟨fun p => reorder_T p c,fun S i j hi hj hij => ?_⟩
  rw [harmonic_entry,harmonic_entry,card_insert_of_notMem (by simp [hi,hij]),
    card_insert_of_notMem hj,show S.card+1+1 = S.card+2 by omega,pow_add,Complex.I_sq]
  simp

theorem binaryHarmonic_iff (hd : 0 < d) (Y : Arr ℝ (format d)) :
    BinaryHarmonic Y ↔ ∃! c : ℂ, Y = T d c := by
  let l : Fin d := ⟨0,hd⟩
  let c : ℂ := ⟨Y (gapWord ∅), -Y (gapWord {l})⟩
  constructor
  · intro h
    have ht := harmonic_T d c
    have he (S : Finset (Fin d)) : Y (gapWord S) = T d c (gapWord S) := by
      induction S using Finset.strongInductionOn with
      | _ S ih =>
        rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
        · simp [harmonic_entry,c]
        rcases (S.erase i).eq_empty_or_nonempty with hs|⟨j,hj⟩
        · have hh : S.card = 1 := by
            have := congrArg Finset.card hs
            rw [card_erase_of_mem hi] at this
            have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
            simp_all only [card_empty]
            omega
          rw [h.1.eq_of_weight (b := gapWord {l}) (by rw [gapWord_weight,gapWord_weight,hh,card_singleton])]
          simp [harmonic_entry,hh,c]
        let B := (S.erase i).erase j
        have hb : B ⊂ S := (erase_ssubset hj).trans (erase_ssubset hi)
        have h₁ : i ∉ B := fun h => notMem_erase i S (mem_erase.mp h).2
        have h₂ : j ∉ B := notMem_erase _ _
        have h₃ : i ≠ j := (mem_erase.mp hj).1.symm
        have hy := h.2 B i j h₁ h₂ h₃
        have hz := ht.2 B i j h₁ h₂ h₃
        have h₄ : insert i (insert j B) = S := by
          unfold B; rw [insert_erase hj,insert_erase hi]
        rw [h₄] at hy hz
        linarith [ih B hb]
    refine ⟨c,funext (fun a => ?_),fun z hz => ?_⟩
    · obtain ⟨S,rfl⟩ := (gapWordEquiv d).surjective a
      exact he S
    · have h₀ := congrFun hz (gapWord ∅)
      have h₁ := congrFun hz (gapWord {l})
      simp [harmonic_entry] at h₀ h₁
      apply Complex.ext <;> simp [c,h₀,h₁]
  · rintro ⟨z,rfl,_⟩
    exact harmonic_T d z

end FlatteningBorderRank.RealExample
