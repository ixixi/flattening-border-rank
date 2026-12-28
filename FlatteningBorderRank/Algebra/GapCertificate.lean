module

public import FlatteningBorderRank.Algebra.GapNodes

/-! # A polynomial certificate for the minimum

Given positive multiples of the logarithmic constraints, the supporting
linear functional is a pairwise sum. One polynomial of degree at most k−1
encodes both these multiples and the coordinates of that functional.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

variable {k : ℕ}

theorem nodeDen_deriv (x : Fin k → ℝ) (i : Fin k) :
    eval (x i) (derivative (Lagrange.nodal univ x)) = nodeDen x i := by
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal, nodeDen]

theorem nodeDen_scale (x : Fin k → ℝ) (a : ℝ) (i : Fin k) :
    nodeDen (fun j => a * x j) i = a ^ (k-1) * nodeDen x i := by
  simp only [nodeDen, ← mul_sub, prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin]

/-- Coordinates in the linearization of a weighted sum of logarithmic constraints. -/
def nodeSlope (x μ : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j, (μ i + μ j) / (x i - x j)

theorem node_log_support {x z : Fin k → ℝ} (hx : StrictAnti x) (hz : StrictAnti z) (i : Fin k) :
    Real.log |nodeDen z i| - Real.log |nodeDen x i| ≤
      ∑ j, ((z i - x i) - (z j - x j)) / (x i - x j) := by
  rw [node_log hz.injective, node_log hx.injective, ← sum_sub_distrib]
  conv_rhs => rw [← sum_erase (a := i) _ (by simp)]
  refine sum_le_sum fun j hj => ?_
  have hne := (mem_erase.mp hj).1
  have hp : 0 < (z i - z j) / (x i - x j) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (hz h)) (sub_neg.mpr (hx h))
    · exact div_pos (sub_pos.mpr (hz h)) (sub_pos.mpr (hx h))
  have hzx := sub_ne_zero.mpr (hz.injective.ne hne.symm)
  have hxx := sub_ne_zero.mpr (hx.injective.ne hne.symm)
  rw [Real.log_abs, Real.log_abs, ← Real.log_div hzx hxx]
  apply (Real.log_le_sub_one_of_pos hp).trans
  exact le_of_eq (by field_simp; ring)

theorem nodeSlope_sum (x μ v : Fin k → ℝ) :
    (∑ i, μ i * ∑ j, (v i - v j) / (x i - x j)) = ∑ i, nodeSlope x μ i * v i := by
  have h (i j : Fin k) :
      μ i * ((v i - v j) / (x i - x j)) =
        μ i / (x i - x j) * v i + μ i / (x j - x i) * v j := by
    rw [← neg_sub (x i) (x j), div_neg]
    ring
  simp only [mul_sum, h, sum_add_distrib]
  rw [sum_comm (f := fun i j => μ i / (x j - x i) * v j)]
  simp only [nodeSlope, add_div, sum_mul, add_mul, sum_add_distrib]

theorem nodeSlope_optimal {y μ : Fin k → ℝ} {c : ℝ} (hk : 2 ≤ k) (hy : y ∈ nodeSet k)
    (hc : 0 < c) (hm : ∀ i, 0 ≤ μ i) (ha : ∀ i, μ i * Real.log |nodeDen y i| = 0)
    (he : ∀ i, nodeSlope y μ i = c * y i) : y = optNodes k := by
  let z := optNodes k
  have hz := optNodes_mem hk
  have h : 0 ≤ ∑ i, μ i * ∑ j, ((z i - y i) - (z j - y j)) / (y i - y j) := by
    refine sum_nonneg fun i _ => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (node_log_support (nodeSet_strict hy) (nodeSet_strict hz) i) (hm i))
    rw [mul_sub, ha, sub_zero]
    exact mul_nonneg (hm i) (Real.log_nonneg (optNodes_den hk i))
  rw [nodeSlope_sum y μ (fun i => z i - y i)] at h
  simp only [he, mul_assoc, ← mul_sum] at h
  have hdot : 0 ≤ ∑ i, y i * (z i - y i) := nonneg_of_mul_nonneg_right h hc
  apply optNodes_unique hk hy
  apply le_antisymm _ (V_le hk hy.2.1 hy.2.2)
  calc
    _ ≤ (∑ i, y i ^ 2) + 2 * ∑ i, y i * (z i - y i) :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hdot)
    _ ≤ ∑ i, z i ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (z i - y i)]
    _ = V k := rfl

theorem nodeSlope_scale {x : Fin k → ℝ} (μ : Fin k → ℝ) {a c : ℝ} (ha : 0 < a)
    (he : ∀ i, nodeSlope x μ i = c * x i) (i : Fin k) :
    nodeSlope (fun j => a * x j) μ i = c / a ^ 2 * (a * x i) := by
  trans nodeSlope x μ i / a
  · simp only [nodeSlope, ← mul_sub, div_eq_mul_inv, mul_inv_rev, sum_mul, mul_assoc]
  rw [he]
  field_simp

theorem nodal_erase_pair {x : Fin k → ℝ} (hi : Function.Injective x)
    {i j : Fin k} (h : j ≠ i) :
    eval (x i) (Lagrange.nodal ((univ.erase i).erase j) x) = nodeDen x i / (x i - x j) := by
  apply (eq_div_iff (sub_ne_zero.mpr (hi.ne h.symm))).mpr
  rw [mul_comm, Lagrange.eval_nodal]
  exact mul_prod_erase _ (fun l => x i - x l) (mem_erase.mpr ⟨h, mem_univ j⟩)

theorem nodal_erase_deriv {x : Fin k → ℝ} (hi : Function.Injective x)
    {i j : Fin k} (h : j ≠ i) :
    eval (x i) (derivative (Lagrange.nodal (univ.erase j) x)) = nodeDen x i / (x i - x j) := by
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_erase.mpr ⟨h.symm, mem_univ i⟩),
    erase_right_comm, nodal_erase_pair hi h]

theorem nodal_erase_deriv_self {x : Fin k → ℝ} (hi : Function.Injective x) (i : Fin k) :
    eval (x i) (derivative (Lagrange.nodal (univ.erase i) x)) =
      ∑ j ∈ univ.erase i, nodeDen x i / (x i - x j) := by
  rw [Lagrange.derivative_nodal, eval_finsetSum]
  exact sum_congr rfl (fun _ hj => nodal_erase_pair hi (mem_erase.mp hj).1)

/-- If B interpolates the weighted nodal derivatives, its derivatives give
the linear functional without a separate computation of the diagonal terms. -/
theorem nodeSlope_poly {x μ : Fin k → ℝ} (hi : Function.Injective x) {B : ℝ[X]}
    (hb : B.natDegree < k) (hv : ∀ i, B.eval (x i) = μ i * nodeDen x i) (i : Fin k) :
    eval (x i) (derivative B) = nodeDen x i * nodeSlope x μ i := by
  have hdeg : B.degree < ↑(univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le le_rfl) (WithBot.coe_lt_coe.mpr hb)
  have hB : B = ∑ j, C (μ j) * Lagrange.nodal (univ.erase j) x := by
    rw [Lagrange.eq_interpolate hi.injOn hdeg, Lagrange.interpolate_apply]
    refine sum_congr rfl fun j hj => ?_
    rw [hv, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hj,
      ← Lagrange.nodal_erase_eq_nodal_div hj, Lagrange.nodalWeight_eq_eval_derivative_nodal hj,
      nodeDen_deriv, ← mul_assoc, ← map_mul, mul_inv_cancel_right₀ (nodeDen_ne_zero hi j)]
  rw [hB, map_sum, eval_finsetSum, ← add_sum_erase _ _ (mem_univ i), derivative_C_mul,
    eval_C_mul, nodal_erase_deriv_self hi, nodeSlope, ← sum_erase univ (a := i)
      (f := fun j => (μ i + μ j) / (x i - x j)) (by simp),
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [derivative_C_mul, eval_C_mul, nodal_erase_deriv hi (mem_erase.mp hj).1]
  ring

end FlatteningBorderRank.RealExample
