module

public import FlatteningBorderRank.Algebra.CapBaseExpansion
public import FlatteningBorderRank.Algebra.CapQuadratic
public import FlatteningBorderRank.Algebra.CapStationary
public import Mathlib.Analysis.Calculus.DSlope

/-! # The change of the Lagrangian along the analytic optimum -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology Asymptotics CapOpt

theorem capTendsto_sq : Tendsto (fun t : ℝ => t^2) (𝓝[≠] 0) (𝓝 0) := by
  simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := {0}ᶜ) (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id)).pow 2)

/-- Strict differentiability controls the change in the spatial variables
even when the time increment is larger. -/
theorem capSecond_motion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → E} {g : ℝ → E → ℝ} (ha : AnalyticAt ℝ X 0)
    (hg : AnalyticAt ℝ (fun z : ℝ × E => g z.1 z.2) (0,X 0)) :
    CapSecond (fun t => g t (X (t^2)) - g t (X 0))
      (fderiv ℝ (g 0) (X 0) (deriv X 0)) := by
  let Z := fun t : ℝ => dslope X 0 (t^2)
  let D := deriv X 0
  let G := fun z : ℝ × E => g z.1 z.2
  let A := fderiv ℝ G (0,X 0)
  let l := 𝓝[≠] (0:ℝ)
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 0) := nhdsWithin_le_nhds
  have hX := ha.continuousAt.tendsto.comp capTendsto_sq
  have hZ : Tendsto Z l (𝓝 D) := by
    simpa only [dslope_same, Z, D, Function.comp_def] using
      (ha.dslope 0).continuousAt.tendsto.comp capTendsto_sq
  have hs (t : ℝ) : ((t,X (t^2)) - (t,X 0)) = (t^2) • ((0:ℝ),Z t) := by
    ext
    · simp
    · simpa [Z] using (sub_smul_dslope X 0 (t^2)).symm
  have h₁ : (fun t : ℝ => (t,X (t^2)) - (t,X 0)) =O[l] (fun t => t^2) := by
    refine IsBigO.of_bound (‖((0:ℝ),D)‖+1) ?_
    have h := ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds hZ).norm
    filter_upwards [h.eventually_lt_const (lt_add_one _)] with t ht'
    rw [hs, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
  have h₂ := hg.hasStrictFDerivAt.isLittleO.comp_tendsto
    ((ht.prodMk_nhds hX).prodMk_nhds (ht.prodMk_nhds tendsto_const_nhds))
  have h₃ := (h₂.trans_isBigO h₁).tendsto_div_nhds_zero
  have h₄ : Tendsto (fun t => A (0,Z t)) l (𝓝 (A (0,D))) :=
    (A.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hZ)
  have hA : fderiv ℝ (g 0) (X 0) = A.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hi : HasFDerivAt (fun x : E => ((0:ℝ),x)) (ContinuousLinearMap.inr ℝ ℝ E) (X 0) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact (hg.differentiableAt.hasFDerivAt.comp (X 0) hi).fderiv
  have h := h₃.add h₄
  rw [zero_add] at h
  rw [CapSecond, hA]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hne := pow_ne_zero 2 (show t ≠ 0 from ht')
  change (g t (X (t^2)) - g t (X 0) - A ((t,X (t^2)) - (t,X 0))) / t^2 +
    A (0,Z t) = (g t (X (t^2)) - g t (X 0) - (g 0 (X (0^2)) - g 0 (X 0))) / t^2
  rw [hs, map_smul, smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hne]
  simp

namespace CapBranch
variable {d k : ℕ} (B : CapBranch d k)

theorem tendsto_X : Tendsto (fun t => B.X (t^2)) (𝓝[≠] (0:ℝ)) (𝓝 (optNodes k,0)) := by
  rw [← B.base]
  exact B.analytic.continuousAt.tendsto.comp capTendsto_sq

theorem tendsto_DS : Tendsto (fun t => dslope B.X 0 (t^2)) (𝓝[≠] (0:ℝ)) (𝓝 (deriv B.X 0)) := by
  rw [← dslope_same]
  exact (B.analytic.dslope 0).continuousAt.tendsto.comp capTendsto_sq

theorem displacement (s : ℝ) : (B.X s).2 = s • (dslope B.X 0 s).2 := by
  simpa [B.base] using congrArg Prod.snd (sub_smul_dslope B.X 0 s).symm

theorem phase_deriv : (deriv B.X 0).2.2 = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq B.tendsto_DS.snd_nhds.snd_nhds (tendsto_const_nhds (x := 0))
  filter_upwards [self_mem_nhdsWithin, B.phase.filter_mono nhdsWithin_le_nhds] with t ht hp
  rw [B.displacement, Prod.smul_snd, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 (show t ≠ 0 from ht))

theorem gradient_limit (hk : 2 ≤ k) (u : CapVars k) :
    fderiv ℝ (capL d k 0) (optNodes k,0) u -
        (∑ i, B.η 0 i * fderiv ℝ (fun x => capG d k 0 x i) (optNodes k,0) u) =
      -fderiv ℝ (capQ d k) (deriv B.X 0) u := by
  let a : CapVars k := (optNodes k,0)
  have hi : Function.Injective a.1 := node_injective (optNodes_den hk)
  have hp : |a.2.2| < 1 := by simp [a]
  have hX := (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from
    nhdsWithin_le_nhds).prodMk_nhds B.tendsto_X
  have hl := ((partial_analytic (f := capL d k) (capL_analytic d 0 hi hp)).continuousAt.clm_apply
    (continuousAt_const (y := u))).tendsto.comp hX
  have hg (i : Fin k) := ((partial_analytic (f := fun t x => capG d k t x i)
    (capG_analytic d 0 hi hp i)).continuousAt.clm_apply
    (continuousAt_const (y := u))).tendsto.comp hX
  have hη := (B.continuous.tendsto.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have hsum := tendsto_finsetSum univ fun i _ => ((tendsto_pi_nhds.mp hη i).mul (hg i))
  have hq := ((capQ_analytic d (deriv B.X 0)).fderiv.continuousAt.clm_apply
    (continuousAt_const (y := u))).tendsto.comp B.tendsto_DS
  refine tendsto_nhds_unique_of_eventuallyEq (hl.sub hsum) hq.neg ?_
  filter_upwards [self_mem_nhdsWithin, B.stationary.filter_mono nhdsWithin_le_nhds] with t ht h
  have he : fderiv ℝ (capQ d k) (B.X (t^2)) u =
      t^2 * fderiv ℝ (capQ d k) (dslope B.X 0 (t^2)) u := by
    rw [(capQ_grad d _ _).1, (capQ_grad d _ _).1, B.displacement]
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · ring
  have hs := h u
  rw [he, ← mul_add] at hs
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans
    ((mul_eq_zero.mp hs).resolve_left (pow_ne_zero 2 (show t ≠ 0 from ht))))

end CapBranch

end FlatteningBorderRank.RealExample
end
end
