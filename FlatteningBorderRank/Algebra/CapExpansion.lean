module

public import FlatteningBorderRank.Algebra.CapErrorDeriv

/-! # Analytic remainder after the fourth-order term -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology CapOpt

variable {d k : ℕ}

theorem CapSecond.congr {f g : ℝ → ℝ} {b : ℝ} (h : CapSecond f b)
    (he : f =ᶠ[𝓝 0] g) : CapSecond g b := by
  unfold CapSecond at *
  refine h.congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  rw [ht, he.eq_of_nhds]

namespace CapBranch
variable (B : CapBranch d k)

theorem lag_fixed (hk : 2 ≤ k) :
    CapSecond (fun t => lag (capL d k) (capG d k) (t,B.η 0) (optNodes k,0))
      (capFixed d k + capMass d k * (V k/2) + ((d:ℝ)/2-1) * capWeightedSquares d k) := by
  have hg (j : Fin k) :
      CapSecond (fun t => B.η 0 j * capG d k t (optNodes k,0) j)
        (-(B.η 0 j * (V k/2 + ((d:ℝ)/2-1) * optNodes k j ^ 2))) := by
    by_cases hj : capActive j
    · simpa only [zero_mul, zero_add, mul_neg] using (CapSecond.const (B.η 0 j)).mul
        (capG_second hk d ((capActive_iff hk j).mp hj))
    · simp only [B.inactive j hj, zero_mul, neg_zero]
      exact CapSecond.const 0
  have h := (capL_second hk d).sub (CapSecond.sum (s := univ) fun j _ => hg j)
  rw [sum_neg_distrib, B.correction hk, sub_neg_eq_add, ← add_assoc] at h
  exact h

theorem lag_motion (hk : 2 ≤ k) :
    CapSecond (fun t => lag (capL d k) (capG d k) (t,B.η 0) (B.X (t^2)) -
      lag (capL d k) (capG d k) (t,B.η 0) (optNodes k,0))
      (-(2 * capQ d k (deriv B.X 0))) := by
  let a : CapVars k := (optNodes k,0)
  have hi : Function.Injective a.1 := node_injective (optNodes_den hk)
  have hp : |a.2.2| < 1 := by simp [a]
  have hL := capL_analytic d 0 hi hp
  have hG := capG_analytic d 0 hi hp
  let g (t : ℝ) := lag (capL d k) (capG d k) (t,B.η 0)
  have ha : AnalyticAt ℝ (fun z : ℝ × CapVars k => g z.1 z.2) (0,B.X 0) := by
    rw [B.base]
    apply hL.fun_sub
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul (hG i)
  have h := capSecond_motion (g := g) B.analytic ha
  have hl : AnalyticAt ℝ (capL d k 0) a :=
    hL.comp (show AnalyticAt ℝ (fun z : CapVars k => ((0:ℝ),z)) a from
      analyticAt_const.prod analyticAt_id)
  have hg (i : Fin k) : AnalyticAt ℝ (fun x => capG d k 0 x i) a :=
    (hG i).comp₂ analyticAt_const analyticAt_id
  have he : fderiv ℝ (capQ d k) (deriv B.X 0) (deriv B.X 0) =
      2 * capQ d k (deriv B.X 0) := by
    rw [(capQ_grad _ _ _).1, capQ, mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · ring
  unfold g at h
  simp only [B.base] at h
  rw [lag_gradient hl hg, B.gradient_limit hk, he] at h
  exact h

theorem capL_branch (hk : 2 ≤ k) :
    CapSecond (fun t => capL d k t (B.X (t^2)))
      (capFixed d k + capMass d k * (V k/2) + ((d:ℝ)/2-1) * capWeightedSquares d k -
        2 * capQ d k (deriv B.X 0)) := by
  rw [sub_eq_add_neg]
  apply ((B.lag_fixed hk).add (B.lag_motion hk)).congr
  filter_upwards [B.active] with t ht
  rw [add_sub_cancel, lag]
  suffices ∑ i, B.η 0 i * capG d k t (B.X (t^2)) i = 0 by rw [this, sub_zero]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : capActive i
  · rw [(ht i).mpr hi, mul_zero]
  · rw [B.inactive i hi, zero_mul]

theorem initial_value : B.F 0 = 0 := by
  have h := B.value.self_of_nhds
  simpa [B.base, capQ] using h

theorem first_slope (hk : 2 ≤ k) (hkd : k < d) :
    dslope B.F 0 0 = ↑(d.choose (k+1)) * V k ∧
    CapSecond (fun t => dslope B.F 0 (t^2))
      (capFixed d k + capMass d k * (V k/2) + ((d:ℝ)/2-1) * capWeightedSquares d k -
        capQ d k (deriv B.X 0)) := by
  have hq : ContinuousAt (fun t : ℝ => capQ d k (dslope B.X 0 (t^2))) 0 := by
    have h₁ : ContinuousAt (fun t : ℝ => dslope B.X 0 (t^2)) 0 :=
      (show ContinuousAt (dslope B.X 0) ((0:ℝ)^2) by
        simpa using (B.analytic.dslope 0).continuousAt).comp (f := fun t : ℝ => t^2) (x := (0:ℝ)) (by fun_prop)
    exact (capQ_analytic d _).continuousAt.comp h₁
  have hs := (CapSecond.sq_mul hq).add (B.capL_branch hk)
  let f (t : ℝ) := t^2 * capQ d k (dslope B.X 0 (t^2)) + capL d k t (B.X (t^2))
  have he : (fun t => dslope B.F 0 (t^2)) =ᶠ[𝓝[≠] (0:ℝ)] f := by
    filter_upwards [self_mem_nhdsWithin, B.value.filter_mono nhdsWithin_le_nhds] with t ht hv
    have h := sub_smul_dslope B.F 0 (t^2)
    rw [sub_zero, smul_eq_mul, B.initial_value, sub_zero, hv] at h
    have hc : capQ d k (B.X (t^2)) = (t^2)^2 * capQ d k (dslope B.X 0 (t^2)) := by
      simp only [capQ, B.displacement, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, mul_pow, mul_add, mul_sum]
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · ring
    rw [hc] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 (show t ≠ 0 from ht))
    rw [h]
    unfold f
    ring
  have h₀ : dslope B.F 0 0 = f 0 :=
    tendsto_nhds_unique_of_eventuallyEq ((B.analyticValue.dslope 0).continuousAt.tendsto.comp
      capTendsto_sq) hs.lim he
  refine ⟨?_,?_⟩
  · simpa [f, B.base, capL_zero hk hkd
      (node_injective (optNodes_den hk)), V] using h₀
  · have he' : f =ᶠ[𝓝 0] fun t => dslope B.F 0 (t^2) := by
      rw [EventuallyEq, ← nhdsNE_sup_pure (0:ℝ)]
      apply eventually_sup.mpr
      exact ⟨he.symm, eventually_pure.mpr (by simpa using h₀.symm)⟩
    have h := hs.congr he'
    simp only [zero_pow (by decide : 2 ≠ 0), dslope_same] at h
    convert h using 1
    ring

theorem second_slope (hk : 2 ≤ k) (hkd : k < d) :
    dslope (dslope B.F 0) 0 0 = capB d k := by
  have h := (B.first_slope hk hkd).2
  rw [B.quadratic_cost hk hkd] at h
  unfold CapSecond at h
  apply tendsto_nhds_unique_of_eventuallyEq (((B.analyticValue.dslope 0).dslope 0).continuousAt.tendsto.comp
    capTendsto_sq) h
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h₁ := sub_smul_dslope (dslope B.F 0) 0 (t^2)
  simp only [smul_eq_mul, sub_zero] at h₁
  simp only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0)]
  rw [eq_div_iff (pow_ne_zero 2 (show t ≠ 0 from ht)), mul_comm, h₁]

/-- A single analytic remainder on a full neighborhood of the origin. -/
theorem expansion (hk : 2 ≤ k) (hkd : k < d) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ s : ℝ,
      B.F s = ↑(d.choose (k+1)) * V k * s + capB d k * s^2 + s^3 * R s := by
  refine ⟨dslope (dslope (dslope B.F 0) 0) 0, ((B.analyticValue.dslope 0).dslope 0).dslope 0,
    fun s => ?_⟩
  have h₀ := sub_smul_dslope B.F 0 s
  have h₁ := sub_smul_dslope (dslope B.F 0) 0 s
  have h₂ := sub_smul_dslope (dslope (dslope B.F 0) 0) 0 s
  simp only [sub_zero, smul_eq_mul, B.initial_value, (B.first_slope hk hkd).1,
    B.second_slope hk hkd] at h₀ h₁ h₂
  linear_combination -h₀ - s*h₁ - s^2*h₂

end CapBranch

end FlatteningBorderRank.RealExample
end
end
