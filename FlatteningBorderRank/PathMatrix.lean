module

public import FlatteningBorderRank.PathSplit
public import FlatteningBorderRank.PathCount
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The matrix expansion over an algebraically closed field -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Finset

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)}
    {T : Choices m (Module.End K V)}

theorem matrix_induction {p : Prices m K} (hp : Appendable p) {f : ℕ → ℕ}
    (hf : FitsSplit f) (M : ℕ)
    (hloc : ∀ (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Nontrivial U]
      (S : Finset (Fin d)) (_ : S.card ≤ M) (B : Choices m (Module.End K U)) (hb : Cross S B),
      (∀ i ∈ S, LocalAt S B i) → Pieces (p S) (word hb) (f (finrank K U)))
    (hs : s.card ≤ M) (hc : Cross s T) : Pieces (p s) (word hc) (f (finrank K V)) := by
  generalize hq : finrank K V = q
  induction q using Nat.strong_induction_on generalizing V s with
  | ind q ih =>
    subst q
    cases subsingleton_or_nontrivial V with
    | inl h =>
      exact (Pieces.zero.mono (Nat.zero_le _)).congr (fun a => Subsingleton.elim ..)
    | inr h =>
      by_cases hl : ∀ i ∈ s, LocalAt s T i
      · exact hloc V s hs T hc hl
      push Not at hl
      obtain ⟨i,hi,h⟩ := hl
      obtain ⟨U,W,H,ha,hb,hu,hw⟩ := fitting_split h
      have e := Submodule.finrank_add_eq_of_isCompl H
      have h₁ := block_cross hc H hu hw
      have h₂ := block_cross hc H.symm hw hu
      have h₃ := h₁.mono (erase_subset i s)
      have hp₁ := ih (finrank K U) (by omega) hs h₁ rfl
      have hp₂ := ih (finrank K W) (by omega) hs h₂ rfl
      have hp₃ := ih (finrank K U) (by omega) ((card_le_card (erase_subset i s)).trans hs) h₃ rfl
      exact (blocks hc hi H hu hw hp hp₁ hp₂ hp₃).mono (by rw [← e]; exact hf _ _ ha hb)

theorem packet_matrix [CharZero K] [IsAlgClosed K] (hc : Cross s T) (w : ℕ → ℕ)
    {f : ℕ → ℕ} (hf : FitsSplit f) (hw : ∀ q, total w q ≤ f q) :
    Pieces (Packet w s) (word hc) (f (finrank K V)) := by
  refine matrix_induction (packet_append w) hf s.card ?_ le_rfl hc
  intro U _ _ _ _ S _ B hb hl
  refine (local_triangular hb hl ?_ w).mono (hw _)
  intro i _ b
  obtain ⟨t,ht⟩ := (B i b).exists_eigenvalue
  refine ⟨t,fun h => ?_⟩
  exact ht.mem_spectrum (by
    change IsUnit (algebraMap K (Module.End K U) t - B i b)
    rw [IsUnit.sub_iff, Algebra.algebraMap_eq_smul_one]
    exact h)

theorem complex_matrix [CharZero K] [IsAlgClosed K] (hc : Cross s T) :
    Pieces (Packet (fun h => 2^h) s) (word hc) (paths (finrank K V)) :=
  packet_matrix hc _ paths_split (fun q => (total_paths q).le)

theorem weighted_matrix [CharZero K] [IsAlgClosed K] (hc : Cross s T) :
    Pieces (Packet liftPrice s) (word hc) (weighted (finrank K V)) :=
  packet_matrix hc _ weighted_split weighted_bound

end FlatteningBorderRank.Paths
