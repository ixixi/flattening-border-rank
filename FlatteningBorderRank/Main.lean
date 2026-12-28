module

public import FlatteningBorderRank.Targets
public import FlatteningBorderRank.Support
public import FlatteningBorderRank.Upstream
public import FlatteningBorderRank.Interpolation.Bounds

/-! # Rank and border rank from all flattenings -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d r : ℕ} {m : Fin d → ℕ}

theorem J_mono : Monotone J := by
  intro a b hab
  unfold J
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain rfl : a = b := by omega
    exact le_rfl
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hab _).trans
    (Nat.pow_le_pow_right hb (by omega))) ?_
  refine (Nat.choose_le_choose _ (show 2 * (a - 1) ≤ 2 * (b - 1) by omega)).trans ?_
  simpa using Nat.choose_le_middle (a - 1) (2 * (b - 1))

theorem J_pos (hr : 1 ≤ r) : 1 ≤ J r := J_one ▸ J_mono hr

theorem two_mul_J_le_H (hr : 2 ≤ r) : 2 * J r ≤ H r := by
  unfold J H
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hr).trans ?_)
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem J_le_H (hr : 1 ≤ r) : J r ≤ H r := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  · exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (two_mul_J_le_H h)

/-- The maximum rank is computed before compression. Since X is recovered by
local maps, compression must preserve this maximum. Zero and product inputs
are both covered by the first alternative. -/
theorem rank_one_or_presentation {𝕂 : Type} [RCLike 𝕂] {X : Arr 𝕂 m}
    (hd : 0 < d) (h : AllCuts r X) :
    RankLE 1 X ∨ ∃ (s : ℕ) (n : Fin d → ℕ) (Y : Arr 𝕂 n)
      (A : (i : Fin d) → Matrix (Fin (m i)) (Fin (n i)) 𝕂),
      s ≤ r ∧ Nonempty (Presentation s Y) ∧ mapAxes A Y = X := by
  obtain ⟨P, _, hP⟩ := Finset.exists_max_image Finset.univ
    (fun S => (flat S X).rank) Finset.univ_nonempty
  let s := (flat P X).rank
  have hs : AllCuts s X := fun S => hP S (Finset.mem_univ _)
  by_cases hsmall : s ≤ 1
  · exact .inl (rank_one_of_allCuts hd (fun S => (hs S).trans hsmall))
  obtain ⟨n, Y, A, hn, hY, hA⟩ := compress hs
  refine .inr ⟨s, n, Y, A, h P, exists_presentation hY (by omega) hn ⟨P, ?_⟩, hA⟩
  have ht := rank_flat_mapAxes A P Y
  rw [hA] at ht
  exact (hY P).antisymm ht

theorem K_pos (hr : 1 ≤ r) : 1 ≤ K r := K_one ▸ K_mono hr

theorem K_le_H (hr : 1 ≤ r) : K r ≤ H r := (K_le_J hr).trans (J_le_H hr)

/-- Complex border rank is bounded independently of the number of axes. -/
theorem border_complex {X : Arr ℂ m} (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X) :
    BorderRankLE (K r) X := by
  rcases rank_one_or_presentation hd h with h | ⟨s, n, Y, A, hs, ⟨p⟩, rfl⟩
  · exact (h.mono (K_pos hr)).border
  · exact (((p.border p.hm).mono p.cost).mono (K_mono hs)).mapAxes A

theorem border_complexified {X : Arr ℝ m} (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X) :
    BorderRankLE (m := m) (K r) (fun a => (X a : ℂ)) :=
  border_complex hr hd (allCuts_complexify h)

theorem ordinary_complex {X : Arr ℂ m} (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X) :
    RankLE (d * K r) X := by
  rcases rank_one_or_presentation hd h with h | ⟨s, n, Y, A, hs, ⟨p⟩, rfl⟩
  · exact h.mono (Nat.mul_pos hd (K_pos hr))
  · exact (((p.ordinaryComplex p.hm).mono (p.ordinaryCost p.cost)).mono (Nat.mul_le_mul_left _ (K_mono hs))).mapAxes A

theorem ordinary_real {X : Arr ℝ m} (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X) :
    RankLE (d * K r) X := by
  rcases rank_one_or_presentation hd h with h | ⟨s, n, Y, A, hs, ⟨p⟩, rfl⟩
  · exact h.mono (Nat.mul_pos hd (K_pos hr))
  · exact (((p.ordinaryReal p.hm).mono (p.ordinaryCost p.cost)).mono (Nat.mul_le_mul_left _ (K_mono hs))).mapAxes A

theorem complex_H {X : Arr ℂ m} (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X) :
    BorderRankLE (H r) X ∧ RankLE (d * H r) X :=
  ⟨(border_complex hr hd h).mono (K_le_H hr),
   (ordinary_complex hr hd h).mono (Nat.mul_le_mul_left _ (K_le_H hr))⟩

theorem real_H {X : Arr ℝ m} (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X) :
    BorderRankLE (m := m) (H r) (fun a => (X a : ℂ)) ∧ RankLE (d * H r) X := by
  exact ⟨(border_complexified hr hd h).mono (K_le_H hr),
    (ordinary_real hr hd h).mono (Nat.mul_le_mul_left _ (K_le_H hr))⟩

theorem complexBorderTarget_proved : ComplexBorderTarget := by
  intro r d hr hd _ _ _ h
  exact (complex_H hr (by omega) h).1

theorem complexifiedRealTarget_proved : ComplexifiedRealTarget := by
  intro r d hr hd _ _ _ h
  exact (real_H hr (by omega) h).1

theorem ordinaryTarget_complex : OrdinaryTarget ℂ := by
  intro r d hr hd _ _ _ h
  exact (complex_H hr (by omega) h).2

theorem ordinaryTarget_real : OrdinaryTarget ℝ := by
  intro r d hr hd _ _ _ h
  exact (real_H hr (by omega) h).2

end FlatteningBorderRank
end
end
