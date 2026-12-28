module

public import FlatteningBorderRank.Algebra.CapSecond

/-! # Two coefficients of centered interpolation

The fourth moment of the reciprocal nodal derivatives follows from an
identity on arbitrary subsets, without solving for elementary symmetric
functions.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

variable {k : ℕ} {y : Fin k → ℝ}

theorem nodeDiff_four (hi : Function.Injective y) (s : Finset (Fin k)) :
    let p (r : ℕ) := ∑ j ∈ s, y j ^ r
    nodeDiff y s (s.card+2) = ((p 1)^3 + 3*p 1*p 2 + 2*p 3)/6 ∧
      nodeDiff y s (s.card+3) = ((p 1)^4 + 6*(p 1)^2*p 2 + 3*(p 2)^2 +
        8*p 1*p 3 + 6*p 4)/24 := by
  induction s using Finset.induction_on with
  | empty => simp [nodeDiff]
  | @insert i s his ih =>
    dsimp only at *
    simp only [card_insert_of_notMem his, sum_insert his]
    have h₃ := nodeDiff_insert hi his (s.card+2)
    have h₂ := (nodeDiff_next hi (insert i s)).2
    rw [card_insert_of_notMem his, sum_insert his, sum_insert his] at h₂
    rw [show s.card+1+1 = s.card+2 by omega] at h₂
    rw [h₂, ih.1] at h₃
    have h₄ := nodeDiff_insert hi his (s.card+3)
    rw [show s.card+2+1 = s.card+3 by omega] at h₃
    rw [ih.2, h₃] at h₄
    rw [show s.card+1+2 = s.card+3 by omega, show s.card+1+3 = s.card+3+1 by omega, h₃, h₄]
    simp only [pow_one]
    constructor <;> ring

/-- The fourth power sum of the optimal nodes. -/
def capFourthSum (k : ℕ) := ∑ i, optNodes k i ^ 4

/-- A fourth-degree expression in the nodes, in terms of power sums. -/
def capE (k : ℕ) := V k ^ 2 / 8 - capFourthSum k / 4

theorem capMoment_four (hk : 2 ≤ k) :
    ∑ j, (nodeDen (optNodes k) j)⁻¹ * optNodes k j ^ (k+3) = (V k/2)^2 - capE k := by
  have h := (nodeDiff_four (node_injective (optNodes_den hk)) univ).2
  simp only [pow_one, optNodes_center hk, nodeDiff, card_univ, Fintype.card_fin] at h
  unfold capE capFourthSum V nodeDen
  rw [h]
  ring

theorem capBasis_second (hk : 3 ≤ k) (hi : Function.Injective y) (hc : ∑ j, y j = 0)
    (j : Fin k) :
    (Lagrange.basis univ y j).coeff (k-3) =
      (y j ^ 2 - (∑ i, y i ^ 2)/2) * (nodeDen y j)⁻¹ := by
  let h := (∑ i, y i ^ 2)/2
  let u (j) := (Lagrange.basis univ y j).coeff (k-3)
  let v (j) := (y j ^ 2 - h) * (nodeDen y j)⁻¹
  suffices u = v from congrFun this j
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
  intro i
  have he (j) : (u-v) j * y j ^ i.val =
      (Lagrange.basis univ y j).coeff (k-3) * y j ^ i.val -
        ((nodeDen y j)⁻¹ * y j ^ (i.val+2) - h * ((nodeDen y j)⁻¹ * y j ^ i.val)) := by
    simp only [u,v,Pi.sub_apply,pow_add]
    ring
  simp only [he, sum_sub_distrib, ← mul_sum, nodeBasis_exact hi i.isLt, nodeMoment_lt hi i.isLt]
  rcases lt_trichotomy (i.val+2) k with hlt | heq | hgt
  · rw [nodeMoment_lt hi hlt]
    split_ifs <;> first | omega | ring
  · rw [heq, nodeMoment_k (by omega) hi hc]
    split_ifs <;> first | omega | ring
  · rw [show i.val+2 = k+1 by omega, nodeMoment_succ (by omega) hi hc]
    unfold h
    split_ifs <;> first | omega | ring

theorem capLow_base (hk : 2 ≤ k) : capLow k (optNodes k,0) (k-2) = 0 := by
  have h : capPhase k 0 (k-2) = 0 := by
    have he := capPhase_two k 0 (k-2)
    rw [Nat.sub_add_cancel hk, capPhase_next hk] at he
    exact neg_eq_zero.mp he.symm
  simp [capLow, h]

theorem capWeight_base (hk : 2 ≤ k) (j : Fin k) :
    capWeight k 0 (optNodes k,0) j = (nodeDen (optNodes k) j)⁻¹ := by
  have hi := node_injective (optNodes_den hk)
  rw [capWeight_zero hk (x := (optNodes k,0)) hi]
  simp [capLow, capPhase_top]

theorem capWeight_second (hk : 2 ≤ k) (j : Fin k) :
    CapSecond (fun t => capWeight k t (optNodes k,0) j)
      ((V k/2 - optNodes k j ^ 2) * (nodeDen (optNodes k) j)⁻¹) := by
  let y := optNodes k
  let f := capLow k (y,0)
  let r (t : ℝ) := sampleRest y f t j
  have hi := node_injective (optNodes_den hk)
  have hf : f (k-1) = 1 := by simp [f, capLow, capPhase_top]
  have he (t : ℝ) : capWeight k t (optNodes k,0) j =
      (nodeDen y j)⁻¹ + t^2 * r t := by
    rw [capWeight, capCenter_eq (optNodes_center hk), scaledWeight_split hk hi (capLow_base hk)]
    change f (k-1) * _ + _ = _
    rw [hf, one_mul]
  have hr : r 0 = (V k/2 - optNodes k j ^ 2) * (nodeDen y j)⁻¹ := by
    rcases hk.eq_or_lt with rfl | hk
    · have hc : optNodes 2 0 + optNodes 2 1 = 0 := by
        simpa only [Fin.sum_univ_two] using optNodes_center (k := 2) le_rfl
      simp only [r, y, sampleRest, Nat.sub_self, range_zero, sum_empty, V, Fin.sum_univ_two]
      fin_cases j <;> simp <;> left <;> rw [show optNodes 2 1 = -optNodes 2 0 by linarith] <;> ring
    · have hm : f (k-3) = -1 := by
        have hu := capPhase_two k 0 (k-3)
        rw [show k-3+2 = k-1 by omega, capPhase_top] at hu
        norm_num at hu
        simp [f, capLow, hu]
      unfold r sampleRest
      rw [sum_eq_single (k-3), hm, capBasis_second hk hi (optNodes_center hk.le),
        Nat.sub_self, pow_zero]
      · unfold V y
        ring
      · intro m hm hne
        have := mem_range.mp hm
        rw [zero_pow (by omega : k-3-m ≠ 0), mul_zero]
      · exact fun h => False.elim (h (mem_range.mpr (by omega)))
  have h := (CapSecond.const ((nodeDen y j)⁻¹)).add
    (CapSecond.sq_mul (show ContinuousAt r 0 by unfold r sampleRest; fun_prop))
  rw [hr, zero_add] at h
  simp only [he]
  exact h

end FlatteningBorderRank.RealExample
end
end
