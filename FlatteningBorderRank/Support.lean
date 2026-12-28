module

public import FlatteningBorderRank.Basic
public import SimApprox.Cut.Local
public import SimApprox.Core.Minors

/-! # Local support compression and change of field -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d r s : ℕ} {m n : Fin d → ℕ} {𝕂 : Type}

theorem H_mono : Monotone H := by
  intro a b hab
  unfold H
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain rfl : a = b := by omega
    exact le_rfl
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hab _).trans
    (Nat.pow_le_pow_right hb (by omega))) ?_
  refine (Nat.choose_le_choose _ (show 2 * (a - 1) ≤ 2 * (b - 1) by omega)).trans ?_
  simpa using Nat.choose_le_middle (a - 1) (2 * (b - 1))

theorem RankLE.mono [Field 𝕂] {X : Arr 𝕂 m} (h : RankLE r X) (h' : r ≤ s) : RankLE s X :=
  let ⟨k, hk, hv⟩ := h
  ⟨k, hk.trans h', hv⟩

theorem BorderRankLE.mono [NormedField 𝕂] {X : Arr 𝕂 m} (h : BorderRankLE r X)
    (h' : r ≤ s) : BorderRankLE s X := by
  intro η hη
  obtain ⟨Y, hY, he⟩ := h η hη
  exact ⟨Y, hY.mono h', he⟩

theorem RankLE.mapAxes [Field 𝕂] {X : Arr 𝕂 m} (h : RankLE r X)
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (m i)) 𝕂) :
    RankLE r (SimApprox.mapAxes A X) := by
  obtain ⟨k, hk, v, hv⟩ := h
  refine ⟨k, hk, fun j i a => ∑ b, A i a b * v j i b, fun a => ?_⟩
  simp only [SimApprox.mapAxes, hv, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem BorderRankLE.mapAxes [RCLike 𝕂] {X : Arr 𝕂 m} (h : BorderRankLE r X)
    (A : (i : Fin d) → Matrix (Fin (n i)) (Fin (m i)) 𝕂) :
    BorderRankLE r (SimApprox.mapAxes A X) := by
  intro η hη
  let f (Y : Arr 𝕂 m) := sqF (SimApprox.mapAxes A X - SimApprox.mapAxes A Y)
  have hc : Continuous f := by
    unfold f sqF SimApprox.mapAxes
    simp only [Pi.sub_apply]
    fun_prop
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := X)) η hη
  obtain ⟨Y, hY, he⟩ := h (δ ^ 2) (pow_pos hδ _)
  have hdist : dist Y X < δ := by
    rw [dist_comm, dist_pi_lt_iff hδ]
    intro a
    rw [dist_eq_norm]
    have hl : ‖X a - Y a‖ ^ 2 ≤ sqF (X - Y) :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖(X - Y) i‖) (Finset.mem_univ a)
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hl.trans_lt he)
  have hx : f X = 0 := by simp [f, sqF]
  have ht := hd hdist
  rw [hx, Real.dist_eq, sub_zero] at ht
  exact ⟨_, hY.mapAxes A, (le_abs_self _).trans_lt ht⟩

/-- Factor each matrix through exactly as many coordinates as its rank. -/
theorem factor_matrix [Field 𝕂] {I J : Type} [Fintype I] (A : Matrix I J 𝕂) :
    ∃ (U : Matrix I (Fin A.rank) 𝕂) (V : Matrix (Fin A.rank) J 𝕂), U * V = A := by
  let W := Submodule.span 𝕂 (Set.range A.col)
  let b := Module.finBasisOfFinrankEq 𝕂 W A.finrank_span_range_col
  let col (j : J) : W := ⟨A.col j, Submodule.subset_span (Set.mem_range_self j)⟩
  refine ⟨Matrix.of fun i k => b k |>.val i, Matrix.of fun k j => b.repr (col j) k, ?_⟩
  ext i j
  have he := congrArg (fun x : W => (x : I → 𝕂) i) (b.sum_repr (col j))
  simpa only [Matrix.mul_apply, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, col, Matrix.col_apply] using he

/-- The local cap can be prescribed independently of the all-cut cap.
Only the singleton flattenings need satisfy it. -/
theorem compress_supports [RCLike 𝕂] {X : Arr 𝕂 m} (h : AllCuts r X)
    (hs : ∀ i, (flat {i} X).rank ≤ s) :
    ∃ (n : Fin d → ℕ) (Y : Arr 𝕂 n) (A : (i : Fin d) → Matrix (Fin (m i)) (Fin (n i)) 𝕂),
      (∀ i, n i ≤ s) ∧ AllCuts r Y ∧ mapAxes A Y = X := by
  obtain ⟨L, hL, he⟩ := project_axes (X := X) (n := s) (fun _ => 0)
    (fun i => ⟨X, hs i, by simp [sqF]⟩) Finset.univ
  have hfix : mapAxes L X = X := by
    rw [Finset.sum_const_zero, sqF] at he
    funext a
    have hz : ‖X a - mapAxes L X a‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg ‖(X - mapAxes L X) i‖) (Finset.mem_univ a)).trans he
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hz.antisymm (sq_nonneg _))))).symm
  choose U V hUV using fun i => factor_matrix (L i)
  let n := fun i => (L i).rank
  refine ⟨n, mapAxes (m' := n) V X, U, fun i => hL i (Finset.mem_univ _), h.mapAxes V, ?_⟩
  have hcomp : mapAxes (fun i => U i * V i) X = mapAxes U (mapAxes (m' := n) V X) := by
    funext a
    simp only [mapAxes, Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.prod_mul_distrib, mul_assoc]
  rw [← hcomp, funext hUV]
  exact hfix

theorem compress [RCLike 𝕂] {X : Arr 𝕂 m} (h : AllCuts r X) :
    ∃ (n : Fin d → ℕ) (Y : Arr 𝕂 n) (A : (i : Fin d) → Matrix (Fin (m i)) (Fin (n i)) 𝕂),
      (∀ i, n i ≤ r) ∧ AllCuts r Y ∧ mapAxes A Y = X :=
  compress_supports h (fun i => h {i})

theorem rank_one_of_allCuts [RCLike 𝕂] {X : Arr 𝕂 m} (hd : 0 < d)
    (h : AllCuts 1 X) : RankLE 1 X := by
  obtain ⟨n, Y, A, hn, _, rfl⟩ := compress h
  apply RankLE.mapAxes
  cases isEmpty_or_nonempty (FullIdx n) with
  | inl he => exact ⟨0, Nat.zero_le _, fun i => Fin.elim0 i, fun a => isEmptyElim a⟩
  | inr he =>
    obtain ⟨a⟩ := he
    have : ∀ i, Subsingleton (Fin (n i)) := fun i =>
      Fintype.card_le_one_iff_subsingleton.mp ((Fintype.card_fin _).trans_le (hn i))
    let i₀ : Fin d := ⟨0, hd⟩
    refine ⟨1, le_rfl, fun _ i _ => if i = i₀ then Y a else 1, fun b => ?_⟩
    rw [Subsingleton.elim b a]
    simp

theorem allCuts_complexify {X : Arr ℝ m} (h : AllCuts r X) :
    AllCuts r (m := m) (fun a => (X a : ℂ)) := by
  intro S
  apply (rank_le_iff_minors _ r).mpr
  intro u v
  have he := congrArg Complex.ofRealHom ((rank_le_iff_minors _ r).mp (h S) u v)
  rw [RingHom.map_det, map_zero] at he
  exact he

end FlatteningBorderRank
end
end
