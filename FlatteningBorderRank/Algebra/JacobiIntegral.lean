module

public import FlatteningBorderRank.Algebra.JacobiOrder
public import FlatteningBorderRank.Algebra.JacobiPrimitive
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integral balance for the Jacobi product -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial intervalIntegral

variable {a b x : ℝ} {m : ℕ}

theorem jacI_deriv (m : ℕ) (a : ℝ) :
    derivative (jacI m a) = -jacH m a := by
  have h : ∑ i ∈ range (m+1), C (jacC m (jacParam a) i) * -((X^2-1) * jacU i) =
      -((X^2-1) * (C ((2:ℝ)^(2*m)) * jacF m a)) := by
    rw [jacF_expand, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [jacI, derivative_C_mul, map_sum]
  simp only [derivative_C_mul, jacPrimitive_deriv, h]
  rw [mul_neg, mul_left_comm (X^2-1) (C _), ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (by positivity), map_one, one_mul, jacH]

theorem jacI_interval (m : ℕ) (a l r : ℝ) :
    (∫ x in l..r, eval x (jacH m a)) = eval l (jacI m a) - eval r (jacI m a) := by
  rw [← neg_sub_neg]
  apply integral_eq_sub_of_hasDerivAt (f := fun x => -eval x (jacI m a)) _
    ((jacH m a).continuous.intervalIntegrable l r)
  intro x _
  simpa only [jacI_deriv, eval_neg, neg_neg] using ((jacI m a).hasDerivAt x).fun_neg

theorem jacI_integral (m : ℕ) (a x : ℝ) :
    eval x (jacI m a) = ∫ t in x..1, eval t (jacH m a) := by
  rw [jacI_interval, jacI_one, sub_zero]

theorem jacI_continuous (m : ℕ) (x : ℝ) :
    Continuous (fun a => eval x (jacI m a)) := by
  simp only [jacI, eval_C_mul, eval_finsetSum]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact ((jacC_continuous m i).comp (show Continuous jacParam by
    unfold jacParam
    fun_prop)).mul continuous_const

theorem jacI_zero_neg (m : ℕ) : eval (-1) (jacI m 0) < 0 := by
  have hs : ∃ x ∈ Set.Ioo (-1 : ℝ) 1, eval x (jacP m 0) ≠ 0 := by
    by_contra! h
    apply (jacP_monic m 0).ne_zero
    apply eq_zero_of_infinite_isRoot
    exact (Set.Ioo_infinite (show (-1:ℝ) < 1 by norm_num)).mono (fun x hx => h x hx)
  obtain ⟨x, hx, h⟩ := hs
  have hf (t : ℝ) : eval t (jacH m 0) = (t^2-1)*eval t (jacP m 0)^2 := by
    simp [jacH, jacF, sq]
  rw [jacI_integral]
  have hi : (∫ t in (-1 : ℝ)..1, eval t (jacH m 0)) < ∫ _ in (-1 : ℝ)..1, (0:ℝ) := by
    apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      (jacH m 0).continuous.continuousOn continuousOn_const
    · intro t ht
      rw [hf]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [ht.1, ht.2]) (sq_nonneg _)
    · refine ⟨x, Set.Ioo_subset_Icc_self hx, ?_⟩
      rw [hf]
      exact mul_neg_of_neg_of_pos (by nlinarith [hx.1, hx.2]) (sq_pos_of_ne_zero h)
  simpa only [integral_zero] using hi

theorem jacI_strict (hm : 1 ≤ m) :
    StrictMonoOn (fun a => eval (-1) (jacI m a)) (Set.Icc 0 (1/2)) := by
  intro a ha b hb hab
  change eval (-1) (jacI m a) < eval (-1) (jacI m b)
  rw [jacI_integral, jacI_integral]
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (jacH m a).continuous.continuousOn (jacH m b).continuous.continuousOn
  · exact fun t ht => jacH_mono hm (Set.Ioc_subset_Icc_self ht) ha hb hab.le
  · exact ⟨0, by norm_num, jacH_strict hm (by norm_num) ha hb hab⟩

/-- For the balanced parameter, the deviation of the tail integral is bounded
by the full integral at the Chebyshev parameter. -/
theorem jacI_bounds (hm : 1 ≤ m) (ha : a ∈ Set.Icc 0 (1/2))
    (hz : eval (-1) (jacI m a) = 0) (hx : x ∈ Set.Icc (-1) 1) :
    eval x (jacI m (1/2)) - eval (-1) (jacI m (1/2)) ≤ eval x (jacI m a) ∧
    eval x (jacI m a) ≤ eval x (jacI m (1/2)) := by
  have h (l r : ℝ) (hl : -1 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) :
      (∫ t in l..r, eval t (jacH m a)) ≤ ∫ t in l..r, eval t (jacH m (1/2)) :=
    integral_mono_on hlr ((jacH m a).continuous.intervalIntegrable l r)
      ((jacH m (1/2)).continuous.intervalIntegrable l r) fun _ ht =>
        jacH_mono hm ⟨hl.trans ht.1, ht.2.trans hr⟩ ha (by norm_num) ha.2
  constructor
  · have h' := h (-1) x le_rfl hx.2 hx.1
    rw [jacI_interval, jacI_interval, hz] at h'
    linarith
  · rw [jacI_integral, jacI_integral]
    exact h x 1 hx.1 le_rfl hx.2

end FlatteningBorderRank.RealExample
