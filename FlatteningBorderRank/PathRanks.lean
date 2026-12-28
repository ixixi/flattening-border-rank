module

public import FlatteningBorderRank.PathPivot

/-! # Border and ordinary ranks from the path expansion -/

@[expose] public section
namespace FlatteningBorderRank
open Paths Module SimApprox Finset

variable {d l r q : ℕ} {m : Fin d → ℕ}

/-- The order-sensitive version of the border rank bound. -/
def pathAtK (l r d : ℕ) : ℕ := l ^ (min d (2*(r-1))-2) * paths r

theorem pathAtK_le (hl : 1 ≤ l) (r d : ℕ) : pathAtK l r d ≤ pathK l r :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl
    (Nat.sub_le_sub_right (min_le_right d _) _))

theorem pathAtK_cost {p : ℕ} (hl : 1 ≤ l) (hq : q ≤ r) (hp : p ≤ d)
    (hc : p ≤ 2*(q-1)) : l^(p-2) * paths q ≤ pathAtK l r d :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hl (by omega)) (paths_mono hq)

theorem pathOrderK_cost {p : ℕ} (hl : 2 ≤ l) (hq : q ≤ r) (h₂ : 2 ≤ p) (hp : p ≤ d)
    (hc : p ≤ 2*(q-1)) : l^(p-2) * ((d-p+1) * paths q) ≤ pathOrderK l r d := by
  let t := min d (2*(r-1))
  have ht : p ≤ t := by unfold t; omega
  have hd : t ≤ d := min_le_left _ _
  rw [← mul_assoc]
  apply Nat.mul_le_mul _ (paths_mono hq)
  have h := orderK_mono_sites (d := d-1) (p := p-1) (t := t-1) hl
    (by omega) (by omega) (by omega)
  rwa [show d-1-(p-1) = d-p by omega,show d-1-(t-1) = d-t by omega,
    Nat.sub_sub,Nat.sub_sub] at h

theorem path_ordinary {K : Type} [RCLike K] {X : Arr K m} (hr : 2 ≤ r) (hd : 0 < d)
    (h : AllCuts r X) (hl : 2 ≤ l) (hs : ∀ i, (flat {i} X).rank ≤ l)
    (matrix : ∀ (n : Fin d → ℕ) (s : Finset (Fin d)) (q : ℕ)
      (T : Choices n (End K (Fin q → K))) (hc : Cross s T),
      Pieces (Product s) (word hc) ((s.card+1) * paths (finrank K (Fin q → K)))) :
    RankLE (pathOrderK l r d) X := by
  rcases path_reduction hd h hs with hx | ⟨q,n,P,Q,L,R,T,hc,A,_,hq,hP,hQ,hD,hp,hm,rfl⟩
  · have h₁ : 0 < paths r := by have := paths_ge r; omega
    exact hx.mono (by unfold pathOrderK; dsimp; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have he : P.card+Q.card ≤ d := by simpa [card_union_of_disjoint hD] using
    (card_le_univ (P ∪ Q))
  have h₂ : 2 ≤ P.card+Q.card := by
    have := card_pos.mpr hP; have := card_pos.mpr hQ; omega
  have hg : (P ∪ Q)ᶜ ⊆ Pᶜ := compl_le_compl subset_union_left
  have hf := (matrix n _ q T hc).rank hP hQ hm hg L R
  rw [Module.finrank_pi, Fintype.card_fin, card_compl, Fintype.card_fin, card_union_of_disjoint hD] at hf
  exact (hf.mono (pathOrderK_cost hl hq h₂ he hp)).mapAxes A

theorem path_border {X : Arr ℂ m} (hr : 2 ≤ r) (hd : 0 < d) (h : AllCuts r X)
    (hl : 1 ≤ l) (hs : ∀ i, (flat {i} X).rank ≤ l) :
    BorderRankLE (pathAtK l r d) X := by
  rcases path_reduction hd h hs with hx | ⟨q,n,P,Q,L,R,T,hc,A,_,hq,hP,hQ,hD,hp,hm,rfl⟩
  · have h₁ : 0 < paths r := by have := paths_ge r; omega
    exact (hx.mono (by unfold pathAtK; exact Nat.one_le_iff_ne_zero.mpr (by positivity))).border
  have he : P.card+Q.card ≤ d := by simpa [card_union_of_disjoint hD] using
    (card_le_univ (P ∪ Q))
  have hg : (P ∪ Q)ᶜ ⊆ Pᶜ := compl_le_compl subset_union_left
  have hf := (complex_matrix hc).border hP hQ hm hg L R
  rw [Module.finrank_pi, Fintype.card_fin] at hf
  exact (hf.mono (pathAtK_cost hl hq he hp)).mapAxes A

theorem path_complex {X : Arr ℂ m} (hr : 2 ≤ r) (hd : 0 < d) (h : AllCuts r X)
    (hl : 2 ≤ l) (hs : ∀ i, (flat {i} X).rank ≤ l) :
    BorderRankLE (pathAtK l r d) X ∧ BorderRankLE (pathK l r) X ∧ RankLE (pathOrderK l r d) X := by
  have hb := path_border hr hd h (by omega : 1 ≤ l) hs
  exact ⟨hb,hb.mono (pathAtK_le (by omega) _ _),path_ordinary hr hd h hl hs
    (fun _ _ _ _ hc => (complex_matrix hc).exact)⟩

theorem path_real {X : Arr ℝ m} (hr : 2 ≤ r) (hd : 0 < d) (h : AllCuts r X)
    (hl : 2 ≤ l) (hs : ∀ i, (flat {i} X).rank ≤ l) :
    BorderRankLE (m := m) (pathAtK l r d) (fun a => (X a : ℂ)) ∧
    BorderRankLE (m := m) (pathK l r) (fun a => (X a : ℂ)) ∧ RankLE (pathOrderK l r d) X := by
  have hb := path_border hr hd (allCuts_complexify h) (by omega : 1 ≤ l) (singleton_complexify hs)
  exact ⟨hb,hb.mono (pathAtK_le (by omega) _ _),path_ordinary hr hd h hl hs
    (fun _ _ _ _ hc => real_matrix hc)⟩

end FlatteningBorderRank
