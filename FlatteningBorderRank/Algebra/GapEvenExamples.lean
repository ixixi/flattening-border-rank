module

public import FlatteningBorderRank.Algebra.GapJacobi
public import FlatteningBorderRank.Algebra.JacobiPrimitive

/-! # Comparisons and small even sizes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

/-- The Chebyshev value bounds the optimum for every n ≥ 2.
The same inequality at n = 1 uses the separate exact value V₂ = 1/2. -/
theorem V_le_cheb {n : ℕ} (hn : 1 ≤ n) :
    V (n+1) ≤ ((n:ℝ)+2) / 2 * ((2:ℝ) ^ (n-1) / n) ^ ((2:ℝ)/n) := by
  rcases hn.eq_or_lt with rfl | hn
  · norm_num [V_two]
  rw [← chebNodes_sq hn]
  exact V_le (by omega) (chebNodes_mem hn).2.1 (chebNodes_mem hn).2.2

theorem optNodes_weight_two (i : Fin 2) : |nodeDen (optNodes 2) i|⁻¹ = 1 := by
  fin_cases i <;> norm_num [optNodes_two, nodeDen_full, Fin.prod_univ_two]

theorem jacI_four (a : ℝ) :
    (jacI 1 a).eval (-1) = 4/15 * (5*a^2-1) := by
  have h : jacC 1 (jacParam a) 0 = jacParam a := by
    rw [jacC.eq_1 1 _ 0]
    norm_num [sum_range_succ, jacC_top, jacFreq, jacRatio]
  norm_num [jacI_scalar, sum_range_succ, h, jacC_top, jacFreq]
  unfold jacParam
  ring

theorem jacI_six (a : ℝ) :
    (jacI 2 a).eval (-1) = -4/945 * (35*a^4 - 91*a^2 + 20) := by
  have h1 : jacC 2 (jacParam a) 1 = jacParam a / 3 := by
    rw [jacC.eq_1 2 _ 1]
    norm_num [sum_range_succ, jacC_top, jacFreq, jacRatio]
  have h0 : jacC 2 (jacParam a) 0 = jacParam a * (1 + jacParam a / 9) := by
    rw [jacC.eq_1 2 _ 0]
    norm_num [sum_range_succ, jacC_top, h1, jacFreq, jacRatio]
    ring_nf; simp
  norm_num [jacI_scalar, sum_range_succ, h0, h1, jacC_top, jacFreq]
  unfold jacParam
  ring

theorem jacI_four_zero {a : ℝ} (ha : 0 < a) (he : (jacI 1 a).eval (-1) = 0) :
    a = 1 / Real.sqrt 5 := by
  rw [jacI_four] at he
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp : 0 < Real.sqrt 5 := by positivity
  rw [eq_div_iff hp.ne']
  have h : (a*Real.sqrt 5)^2 = 1 := by rw [mul_pow, hs]; linarith
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith [mul_pos ha hp])

theorem jacI_six_zero {a : ℝ} (ha : a ∈ Set.Ioo 0 (1/2)) (he : (jacI 2 a).eval (-1) = 0) :
    a^2 = (91-3*Real.sqrt 609)/70 := by
  rw [jacI_six] at he
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 609 by norm_num)
  have hp : 0 < Real.sqrt 609 := by positivity
  have h : (91-70*a^2)^2 = (3*Real.sqrt 609)^2 := by rw [mul_pow, hs]; linarith
  have h' : 0 < 91 - 70*a^2 := by nlinarith [ha.1, ha.2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> linarith

end FlatteningBorderRank.RealExample
