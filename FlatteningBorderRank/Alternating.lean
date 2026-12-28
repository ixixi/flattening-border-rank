module

public import FlatteningBorderRank.Lower
public import Mathlib.Topology.Instances.Matrix

/-! # The alternating tensor in three dimensions -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Cube
open SimApprox Matrix

abbrev Slot := Fin 3 × Fin 3

def skew {F : Type} [Ring F] (x : Fin 3 → F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, x 2, -x 1; -x 2, 0, x 0; x 1, -x 0, 0]

theorem skew_rank (x : Fin 3 → ℂ) : (skew x).rank ≤ 2 := by
  have hd : (skew x).det = 0 := by
    simp [Matrix.det_fin_three, skew]
    ring
  by_contra! hs
  have ht := (skew x).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at ht
  have hk : LinearMap.ker (skew x).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hu := Matrix.mulVec_injective_iff_isUnit.mp (show Function.Injective (skew x).mulVec from
    LinearMap.ker_eq_bot.mp hk)
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)) hd

/-- The Koszul flattening on the first factor. -/
def koszul (Y : Arr ℂ (format 3)) : Matrix Slot Slot ℂ :=
  Matrix.of fun i j => skew (fun t => Y ![t,i.2,j.2]) i.1 j.1

private theorem rank_add (A B : Matrix Slot Slot ℂ) :
    (A+B).rank ≤ A.rank + B.rank := by
  simp only [← Matrix.finrank_range_mulVecLin]
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  exact Submodule.mem_sup.mpr ⟨_, ⟨v,rfl⟩, _, ⟨v,rfl⟩, (Matrix.add_mulVec A B v).symm⟩

theorem koszul_rank {k : ℕ} {Y : Arr ℂ (format 3)} (h : RankLE k Y) :
    (koszul Y).rank ≤ 2*k := by
  obtain ⟨l, hl, v, hv⟩ := h
  let M (t : Fin l) := Matrix.of fun (i j : Slot) =>
    skew (v t 0) i.1 j.1 * v t 1 i.2 * v t 2 j.2
  have hs (t : Fin l) : (M t).rank ≤ 2 := by
    let A := Matrix.of fun (i : Slot) (j : Fin 3) => if i.1 = j then v t 1 i.2 else 0
    let B := Matrix.of fun (i : Fin 3) (j : Slot) => if i = j.1 then v t 2 j.2 else 0
    have he : M t = A * skew (v t 0) * B := by
      ext i j
      simp [Matrix.mul_apply, A, B, M, ite_mul, mul_comm]
    rw [he]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (skew_rank _))
  have he : koszul Y = ∑ t, M t := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;>
      simp [koszul, Matrix.sum_apply, M, skew, hv, Fin.prod_univ_three]
  have hsum (S : Finset (Fin l)) : (∑ t ∈ S, M t).rank ≤ 2*S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert t S ht ih =>
      rw [Finset.sum_insert ht, Finset.card_insert_of_notMem ht]
      exact (rank_add _ _).trans (by have := hs t; omega)
  rw [he]
  exact (hsum Finset.univ).trans (by rw [Finset.card_univ, Fintype.card_fin]; omega)

theorem koszul_continuous : Continuous koszul := by
  apply continuous_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [koszul, skew] <;> fun_prop

theorem koszul_det {Y : Arr ℂ (format 3)} (h : BorderRankLE 4 Y) :
    (koszul Y).det = 0 := by
  refine continuous_obstruction _ koszul_continuous.matrix_det (fun Z hz => ?_) h
  by_contra hn
  have hs := koszul_rank hz
  rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_prod, Fintype.card_fin] at hs
  omega

def alternating (a : FullIdx (format 3)) : ℝ :=
  skew (fun t => if a 0 = t then (1 : ℝ) else 0) (a 1) (a 2)

theorem alternating_orientation : alternating ![(0 : Fin 3),1,2] = 1 := by
  simp [alternating, skew]

theorem koszul_entries (Y : Arr ℂ (format 3)) (i a j b : Fin 3) :
    koszul Y (i,a) (j,b) =
      ∑ t : Fin 3, (alternating ![i,j,t] : ℂ) * Y ![t,a,b] := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three, koszul, alternating, skew]

theorem alternating_action (f : Slot → ℂ) (i j : Fin 3) :
    (koszul (fun a => (alternating a : ℂ)) *ᵥ f) (i,j) =
    (if i = j then ∑ t : Fin 3, f (t,t) else 0) - f (j,i) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, koszul,
      alternating, skew] <;> ring

theorem alternating_det : (koszul (fun a => (alternating a : ℂ))).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro f g h
  have he (i j : Fin 3) := congrFun h (i,j)
  simp only [alternating_action] at he
  have ht : ∑ i : Fin 3, f (i,i) = ∑ i : Fin 3, g (i,i) := by
    have h₀ := he 0 0
    have h₁ := he 1 1
    have h₂ := he 2 2
    simp only [ite_true, Fin.sum_univ_three] at h₀ h₁ h₂ ⊢
    linear_combination (h₀+h₁+h₂)/2
  funext p
  obtain ⟨i,j⟩ := p
  have := he j i
  rw [ht] at this
  exact sub_right_inj.mp this

theorem alternating_lower :
    AllCuts 3 alternating ∧
    ¬ BorderRankLE (m := format 3) 4 (fun a => (alternating a : ℂ)) :=
  ⟨allCuts (by decide) alternating, fun h => alternating_det (koszul_det h)⟩

end FlatteningBorderRank.Cube
end
end
