module

public import FlatteningBorderRank.Algebra.GapCertificate
public import FlatteningBorderRank.Algebra.GapSmall
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Chebyshev extrema and their nodal derivatives -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial Polynomial.Chebyshev Real

variable {n : ℕ}

/-- The n+1 extrema in descending order. -/
def chebX (n : ℕ) (i : Fin (n+1)) : ℝ := Chebyshev.node n i.val

def chebScale (n : ℕ) : ℝ := ((2:ℝ) ^ (n-1) / n) ^ (n : ℝ)⁻¹

def chebNodes (n : ℕ) (i : Fin (n+1)) : ℝ := chebScale n * chebX n i

theorem chebScale_pos (hn : 2 ≤ n) : 0 < chebScale n := by
  have : 0 < n := by omega
  unfold chebScale
  positivity

theorem chebScale_pow (hn : 2 ≤ n) : chebScale n ^ n = 2 ^ (n-1) / n :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem chebX_anti (n : ℕ) : StrictAnti (chebX n) := fun _ j hij =>
  node_lt (Nat.le_of_lt_succ j.isLt) hij

theorem chebX_rev (hn : 2 ≤ n) (i : Fin (n+1)) : chebX n i.rev = -chebX n i := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [chebX, chebX, Chebyshev.node, Chebyshev.node, ← cos_pi_sub]
  congr 1
  rw [Fin.val_rev, Nat.succ_sub_succ, Nat.cast_sub (by omega)]
  field_simp

theorem chebX_sum (hn : 2 ≤ n) : ∑ i, chebX n i = 0 := by
  have h := Equiv.sum_comp Fin.revPerm (chebX n)
  simp only [Fin.revPerm_apply, chebX_rev hn, sum_neg_distrib] at h
  linarith

theorem chebX_sq (hn : 2 ≤ n) : ∑ i, chebX n i ^ 2 = ((n:ℝ)+2)/2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hpi : 0 < π := pi_pos
  have h : ∀ k : ℤ, 2 * π / n ≠ k * (2 * π) := by
    intro k he
    have he' : (k : ℝ) * n = 1 := by
      rw [div_eq_iff hn0.ne'] at he
      apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
      linear_combination -he
    rcases le_or_gt k 0 with hk | hk
    · have h0 : (k:ℝ) ≤ 0 := by exact_mod_cast hk
      nlinarith
    · have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
  have hsum := Real.sum_cos n h 0
  rw [show (n:ℝ) * (2*π / n) / 2 = π by field_simp, Real.sin_pi, zero_mul, zero_div] at hsum
  rw [Fin.sum_univ_castSucc]
  have hs : ∑ i : Fin n, chebX n i.castSucc ^ 2 = (n:ℝ)/2 := by
    change (∑ i : Fin n, Chebyshev.node n i.val ^ 2) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => Chebyshev.node n j ^ 2)]
    have he (j : ℕ) : Chebyshev.node n j ^ 2 =
        1/2 + cos (2 * π / n * j + 0) * (1/2) := by
      rw [Chebyshev.node, Real.cos_sq, show 2 * (j * π / n) = 2 * π / n * j + 0 by ring]
      ring
    simp only [he, sum_add_distrib, ← sum_mul, hsum, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hs, chebX, Fin.val_last, node_eq_neg_one (by omega)]
  ring

theorem chebX_T (i : Fin (n+1)) :
    eval (chebX n i) (Chebyshev.T ℝ n) = (-1) ^ i.val :=
  eval_T_real_node (mem_Iic.mpr (by omega))

theorem chebX_endpoint (hn : 2 ≤ n) (i : Fin (n+1)) (h : i = 0 ∨ i = Fin.last n) :
    chebX n i ^ 2 = 1 := by
  rcases h with rfl | rfl
  · simp [chebX, node_eq_one]
  · simp [chebX, node_eq_neg_one (by omega : n ≠ 0)]

theorem chebX_inner (hn : 2 ≤ n) {i : Fin (n+1)} (hi : ¬(i = 0 ∨ i = Fin.last n)) :
    2 / (n : ℝ) ≤ sin (i.val * π / n) := by
  have h0 : 0 < i.val := Nat.pos_of_ne_zero fun he => hi (.inl (Fin.ext he))
  have h1 : i.val < n := by
    have : i ≠ Fin.last n := fun he => hi (.inr he)
    exact Fin.lt_last_iff_ne_last.mpr this
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hπ := Real.pi_pos
  have h₀ : (1:ℝ) ≤ i.val := by exact_mod_cast h0
  have h₁ : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast h1
  have hA : π / n ≤ i.val * π / n :=
    div_le_div_of_nonneg_right (by nlinarith) hn'.le
  have hB : π / n ≤ π - i.val * π / n := by
    field_simp
    nlinarith
  have aux (x : ℝ) (hl : π/n ≤ x) (hr : x ≤ π/2) : 2/(n:ℝ) ≤ sin x := by
    apply le_trans _ (Real.mul_le_sin (by exact le_trans (by positivity) hl) hr)
    rw [show 2 / (n:ℝ) = 2 / π * (π/n) by field_simp]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  rcases le_total (i.val * π / n) (π / 2) with h | h
  · exact aux _ hA h
  · rw [← sin_pi_sub]
    exact aux _ hB (by linarith)

theorem chebX_U (hn : 2 ≤ n) {i : Fin (n+1)} (hi : ¬(i = 0 ∨ i = Fin.last n)) :
    eval (chebX n i) (U ℝ (n-1)) = 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < sin (i.val * π / n) := lt_of_lt_of_le (by positivity) (chebX_inner hn hi)
  apply mul_right_cancel₀ hs.ne'
  rw [chebX, Chebyshev.node, U_real_cos, zero_mul]
  push_cast
  rw [show ((n:ℝ)-1+1) * (i.val * π / n) = i.val * π by field_simp; ring, sin_nat_mul_pi]

/-- Unnormalized polynomial with the extrema as roots. -/
def chebH (n : ℕ) : ℝ[X] := (X ^ 2 - 1) * U ℝ (n-1)

theorem chebH_eval (hn : 2 ≤ n) (i : Fin (n+1)) : eval (chebX n i) (chebH n) = 0 := by
  rw [chebH, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  by_cases hi : i = 0 ∨ i = Fin.last n
  · rw [chebX_endpoint hn i hi, sub_self, zero_mul]
  · rw [chebX_U hn hi, mul_zero]

theorem chebH_nodal (hn : 2 ≤ n) :
    chebH n = Polynomial.C (2 ^ (n-1)) * Lagrange.nodal univ (chebX n) := by
  have hs : (n:ℤ) - 1 = ↑(n-1 : ℕ) := by omega
  have hd : (chebH n).degree = ↑(n+1 : ℕ) := by
    rw [chebH, degree_mul, hs, degree_U_natCast, ← map_one (Polynomial.C (R := ℝ)),
      degree_X_pow_sub_C (by decide), ← Nat.cast_add, show 2 + (n-1) = n+1 by omega]
  apply eq_of_degree_le_of_eval_index_eq univ (chebX_anti n).injective.injOn
  · rw [hd, card_univ, Fintype.card_fin]
  · rw [hd, degree_C_mul (by positivity), Lagrange.degree_nodal, card_univ, Fintype.card_fin]
  · rw [chebH, leadingCoeff_mul, leadingCoeff_mul, Lagrange.nodal_monic.leadingCoeff,
      leadingCoeff_C, hs, leadingCoeff_U_natCast, ← map_one (Polynomial.C (R := ℝ)),
      leadingCoeff_X_pow_sub_C (by decide), one_mul, mul_one]
  · intro i hi
    rw [chebH_eval hn, eval_C_mul, Lagrange.eval_nodal_at_node hi, mul_zero]

theorem chebH_deriv (n : ℕ) (z : ℝ) :
    eval z (derivative (chebH n)) =
      n * eval z (Chebyshev.T ℝ n) + z * eval z (U ℝ (n-1)) := by
  have h := congrArg (eval z) (add_one_mul_T_eq_poly_in_U (R := ℝ) ((n:ℤ)-1))
  rw [sub_add_cancel] at h
  simp only [eval_mul, eval_add, eval_sub, eval_intCast, eval_one, eval_X, eval_pow] at h
  push_cast at h
  simp only [chebH, derivative_mul, derivative_sub, derivative_one, derivative_X_pow, eval_add,
    eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_zero, eval_one]
  norm_num
  linear_combination -h

theorem chebH_deriv_endpoint (hn : 2 ≤ n) (i : Fin (n+1)) (hi : i = 0 ∨ i = Fin.last n) :
    eval (chebX n i) (derivative (chebH n)) = 2 * n * (-1) ^ i.val := by
  have h := congrArg (eval (chebX n i)) (add_one_mul_T_eq_poly_in_U (R := ℝ) ((n:ℤ)-1))
  rw [sub_add_cancel] at h
  simp only [eval_mul, eval_add, eval_sub, eval_intCast, eval_one, eval_X, eval_pow, chebX_T,
    chebX_endpoint hn i hi, sub_self, zero_mul, sub_zero] at h
  push_cast at h
  rw [chebH_deriv, chebX_T]
  linear_combination -h

theorem chebH_deriv_inner (hn : 2 ≤ n) {i : Fin (n+1)} (hi : ¬(i = 0 ∨ i = Fin.last n)) :
    eval (chebX n i) (derivative (chebH n)) = n * (-1) ^ i.val := by
  rw [chebH_deriv, chebX_T, chebX_U hn hi, mul_zero, add_zero]

theorem chebNodes_den (hn : 2 ≤ n) (i : Fin (n+1)) :
    nodeDen (chebNodes n) i = (if i = 0 ∨ i = Fin.last n then 2 else 1) * (-1) ^ i.val := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : eval (chebX n i) (derivative (chebH n)) = 2 ^ (n-1) * nodeDen (chebX n) i := by
    rw [chebH_nodal hn, derivative_C_mul, eval_C_mul, nodeDen_deriv]
  unfold chebNodes
  rw [nodeDen_scale, Nat.add_sub_cancel, chebScale_pow hn,
    div_mul_eq_mul_div, ← hd]
  split
  · next hi => rw [chebH_deriv_endpoint hn i hi]; field_simp
  · next hi => rw [chebH_deriv_inner hn hi]; field_simp

theorem chebNodes_abs_den (hn : 2 ≤ n) (i : Fin (n+1)) :
    |nodeDen (chebNodes n) i| = if i = 0 ∨ i = Fin.last n then 2 else 1 := by
  rw [chebNodes_den hn, abs_mul, abs_neg_one_pow, mul_one]
  split <;> norm_num

theorem chebNodes_mem (hn : 2 ≤ n) : chebNodes n ∈ nodeSet (n+1) := by
  refine ⟨fun _ _ h => mul_le_mul_of_nonneg_left ((chebX_anti n).antitone h)
    (chebScale_pos hn).le, ?_, fun i => ?_⟩
  · simp only [chebNodes, ← mul_sum, chebX_sum hn, mul_zero]
  · rw [chebNodes_abs_den hn]
    split <;> norm_num

end FlatteningBorderRank.RealExample
