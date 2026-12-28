module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Analytic local inversion and directional derivatives -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

namespace CapOpt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A local analytic right inverse with a prescribed value. -/
theorem rightInverse [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → F} {a : E} (ha : AnalyticAt ℝ f a)
    (hi : ∀ v, fderiv ℝ f a v = 0 → v = 0) :
    ∃ g : F → E, AnalyticAt ℝ g (f a) ∧ g (f a) = a ∧
      ∀ᶠ b in 𝓝 (f a), f (g b) = b := by
  let := FiniteDimensional.completeSpace ℝ E
  let D := (fderiv ℝ f a).toLinearMap
  have hD : Function.Injective D := by
    intro x y h
    exact sub_eq_zero.mp (hi (x-y) (by rw [map_sub]; exact sub_eq_zero.mpr h))
  let i := (LinearEquiv.ofBijective D ⟨hD,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hD⟩).toContinuousLinearEquiv
  have hf : HasStrictFDerivAt f i.toContinuousLinearMap a := ha.hasStrictFDerivAt
  let R := hf.toOpenPartialHomeomorph f
  have hs : a ∈ R.source := hf.mem_toOpenPartialHomeomorph_source
  refine ⟨R.symm, R.analyticAt_symm' (i := i) hs ha rfl, R.left_inv hs, ?_⟩
  exact (R.open_target.eventually_mem (R.map_source hs)).mono fun b hb => R.right_inv hb

theorem dual_dim [FiniteDimensional ℝ E] :
    Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap :
    (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq, Module.finrank_linearMap_self]

set_option backward.isDefEq.respectTransparency false in
theorem partial_analytic {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : E → F → G} {p : E × F}
    (ha : AnalyticAt ℝ (fun z : E × F => f z.1 z.2) p) :
    AnalyticAt ℝ (fun z : E × F => fderiv ℝ (f z.1) z.2) p := by
  let D := (ContinuousLinearMap.compL ℝ F (E × F) G).flip (ContinuousLinearMap.inr ℝ E F)
  have h := (D.analyticAt _).comp ha.fderiv
  apply h.congr
  filter_upwards [ha.eventually_analyticAt] with z hz
  let g := fun x : F => (z.1,x)
  have hg : HasFDerivAt g (ContinuousLinearMap.inr ℝ E F) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
  exact ((hz.differentiableAt.hasFDerivAt.comp z.2 hg).fderiv).symm

def curv (f : E → ℝ) (x u : E) : ℝ := fderiv ℝ (fderiv ℝ f) x u u

theorem curv_smul (f : E → ℝ) (x u : E) (c : ℝ) :
    curv f x (c • u) = c^2 * curv f x u := by
  simp [curv, sq, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem curv_cont {f : E → F → ℝ} {p : E × F}
    (ha : AnalyticAt ℝ (fun z : E × F => f z.1 z.2) p) (u : F) :
    ContinuousAt (fun z : (E × F) × F => curv (f z.1.1) z.1.2 z.2) (p,u) := by
  have h' := partial_analytic (f := fun e => fderiv ℝ (f e)) (partial_analytic ha)
  have h0 : ContinuousAt (fun z : E × F => fderiv ℝ (fderiv ℝ (f z.1)) z.2) p := h'.continuousAt
  have h'' : ContinuousAt
      (fun z : (E × F) × F => fderiv ℝ (fderiv ℝ (f z.1.1)) z.1.2) (p,u) :=
    (show ContinuousAt (fun z : E × F => fderiv ℝ (fderiv ℝ (f z.1)) z.2) (p,u).1 from h0).comp (x := (p,u)) continuousAt_fst
  exact (h''.clm_apply continuousAt_snd).clm_apply continuousAt_snd

theorem line_deriv (x u : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • u) u s := by
  simpa using ((hasDerivAt_id' s).smul_const u).const_add x

set_option backward.isDefEq.respectTransparency false in
theorem deriv_line {f : E → F} {x u : E} {s : ℝ}
    (ha : AnalyticAt ℝ f (x + s • u)) :
    HasDerivAt (fun r : ℝ => f (x + r • u)) (fderiv ℝ f (x + s • u) u) s :=
  HasFDerivAt.comp_hasDerivAt s ha.differentiableAt.hasFDerivAt (line_deriv x u s)

theorem deriv_line_zero {f : E → F} {x : E} (ha : AnalyticAt ℝ f x) (u : E) :
    HasDerivAt (fun r : ℝ => f (x + r • u)) (fderiv ℝ f x u) 0 :=
  HasFDerivAt.comp_hasDerivAt_of_eq 0 ha.differentiableAt.hasFDerivAt (line_deriv x u 0) (by simp)

theorem curv_line {f : E → ℝ} {x u : E} {s : ℝ}
    (ha : AnalyticAt ℝ f (x + s • u)) :
    HasDerivAt (fun r : ℝ => fderiv ℝ f (x + r • u) u) (curv f (x + s • u) u) s := by
  simpa only [map_zero, add_zero, curv] using
    (deriv_line (x := x) (u := u) (s := s) ha.fderiv).clm_apply (hasDerivAt_const s u)

/-- A two-step mean value argument along a ray. -/
theorem mean_value {f : E → ℝ} {x u : E} {b : ℝ} (hb : 0 < b)
    (ha : ∀ s ∈ Set.Icc 0 b, AnalyticAt ℝ f (x + s • u)) :
    ∃ c ∈ Set.Ioo 0 b, ∃ r : ℝ, 0 < r ∧
      f (x + b • u) - f x - b * fderiv ℝ f x u = r * curv f (x + c • u) u := by
  let g := fun s : ℝ => f (x + s • u)
  let g' := fun s : ℝ => fderiv ℝ f (x + s • u) u
  have hg (s : ℝ) (hs : s ∈ Set.Icc 0 b) : HasDerivAt g (g' s) s := deriv_line (ha s hs)
  obtain ⟨d, hd, he⟩ := exists_hasDerivAt_eq_slope g g' hb
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => hg s (Set.Ioo_subset_Icc_self hs))
  have hg' (s : ℝ) (hs : s ∈ Set.Icc 0 d) :
      HasDerivAt g' (curv f (x + s • u) u) s :=
    curv_line (ha s ⟨hs.1, hs.2.trans hd.2.le⟩)
  obtain ⟨c, hc, hr⟩ := exists_hasDerivAt_eq_slope g' _ hd.1
    (fun s hs => (hg' s hs).continuousAt.continuousWithinAt)
    (fun s hs => hg' s (Set.Ioo_subset_Icc_self hs))
  refine ⟨c, ⟨hc.1, hc.2.trans hd.2⟩, b*d, mul_pos hb hd.1, ?_⟩
  simp only [g, g', zero_smul, add_zero, sub_zero] at he hr
  rw [eq_div_iff hb.ne'] at he
  rw [eq_div_iff hd.1.ne'] at hr
  linear_combination -he - b * hr

/-- A quadratic supporting function determines the first derivative and
gives a lower bound on the second derivative in a single direction. -/
theorem support {f : E → ℝ} {x u : E} {d q : ℝ} (ha : AnalyticAt ℝ f x)
    (hs : ∀ᶠ s : ℝ in 𝓝 0, f x + s*d + s^2*q ≤ f (x + s • u)) :
    fderiv ℝ f x u = d ∧ 2*q ≤ curv f x u := by
  let g := fun s : ℝ => f (x + s • u) - s*d - s^2*q
  have hmin : IsLocalMin g 0 := by
    filter_upwards [hs] with s h
    show g 0 ≤ g s
    simp only [g, zero_smul, add_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    linarith
  have hd := ((deriv_line_zero ha u).sub ((hasDerivAt_id' (0:ℝ)).mul_const d)).sub
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const q)
  have he : fderiv ℝ f x u = d := by
    have hz := hmin.hasDerivAt_eq_zero hd
    simpa [sub_eq_zero] using hz
  refine ⟨he, ?_⟩
  by_contra! hh
  have hc : ContinuousAt (fun y => curv f y u) x :=
    (ha.fderiv.fderiv.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have ht : Tendsto (fun s : ℝ => x + s • u) (𝓝 0) (𝓝 x) :=
    (by simpa using (line_deriv x u 0).continuousAt.tendsto)
  have hev := hs.and (ht.eventually (ha.eventually_analyticAt.and
    (hc.eventually (gt_mem_nhds hh))))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hev
  have hp : 0 < r / 2 := by positivity
  have hm (s : ℝ) (h : s ∈ Set.Icc 0 (r/2)) : s ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h.1]
    linarith [h.2]
  /- Subtract the quadratic before applying the mean value theorem. -/
  let h := fun s : ℝ => fderiv ℝ f (x + s • u) u - d - 2*s*q
  have hh' (s : ℝ) (h0 : s ∈ Set.Icc 0 (r/2)) : HasDerivAt g (h s) s := by
    simpa [g, h] using! ((deriv_line (x := x) (u := u) (s := s) (hr' (hm s h0)).2.1).sub
      ((hasDerivAt_id' s).mul_const d)).sub (((hasDerivAt_id' s).pow 2).mul_const q)
  obtain ⟨b, hb, hb'⟩ := exists_hasDerivAt_eq_slope g h hp
    (fun s h0 => (hh' s h0).continuousAt.continuousWithinAt)
    (fun s h0 => hh' s (Set.Ioo_subset_Icc_self h0))
  have hn : 0 ≤ h b := by
    rw [hb']
    exact div_nonneg (sub_nonneg.mpr ((show g 0 ≤ g (r/2) from by
      simpa [g] using (show f x ≤ g (r/2) from by
        have := (hr' (hm _ (Set.right_mem_Icc.mpr hp.le))).1
        unfold g
        linarith)))) (by linarith)
  have h'' (s : ℝ) (h0 : s ∈ Set.Icc 0 b) :
      HasDerivAt h (curv f (x + s • u) u - 2*q) s := by
    have ha' := (hr' (hm s ⟨h0.1, h0.2.trans hb.2.le⟩)).2.1
    simpa [h] using! ((curv_line (x := x) (u := u) (s := s) ha').sub_const d).sub
      (((hasDerivAt_id' s).const_mul 2).mul_const q)
  obtain ⟨c, hc', hc''⟩ := exists_hasDerivAt_eq_slope h _ hb.1
    (fun s h0 => (h'' s h0).continuousAt.continuousWithinAt)
    (fun s h0 => h'' s (Set.Ioo_subset_Icc_self h0))
  have hh0 : h 0 = 0 := by simp [h, he]
  rw [hh0, sub_zero, sub_zero] at hc''
  have ht' : curv f (x + c • u) u < 2*q := (hr' (hm c ⟨hc'.1.le, (hc'.2.trans hb.2).le⟩)).2.2
  exact (sub_neg.mpr ht').not_ge (hc''.symm ▸ div_nonneg hn hb.1.le)

end CapOpt
end FlatteningBorderRank.RealExample
end
end
