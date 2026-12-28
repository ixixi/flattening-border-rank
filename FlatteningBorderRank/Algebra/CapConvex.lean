module

public import FlatteningBorderRank.Algebra.CapDifferential
public import Mathlib.Analysis.Analytic.Constructions

/-! # A strict comparison for objectives on two scales -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

namespace CapOpt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem curv_add {f g : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) (a : ℝ) (u : E) :
    curv (f + a • g) x u = curv f x u + a * curv g x u := by
  have hh : fderiv ℝ (f + a • g) =ᶠ[𝓝 x] fderiv ℝ f + a • fderiv ℝ g := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hy hz
    rw [fderiv_add hy.differentiableAt (hz.differentiableAt.const_smul a),
      fderiv_const_smul hz.differentiableAt]
    rfl
  rw [curv, hh.fderiv_eq,
    fderiv_add hf.fderiv.differentiableAt (hg.fderiv.differentiableAt.const_smul a),
    fderiv_const_smul hg.fderiv.differentiableAt]
  simp [curv]

variable [FiniteDimensional ℝ E]

/-- Each unit vector either sees the positive curvature of the leading
term or sees the positive curvature of the correction. Compactness then
gives a uniform neighborhood. -/
theorem two_scale_curvature {Q : E → ℝ} {R : ℝ → E → ℝ} {a : E}
    (hQ : ∀ x, AnalyticAt ℝ Q x)
    (hR : AnalyticAt ℝ (fun z : ℝ × E => R z.1 z.2) (0,a))
    (hn : ∀ x u, 0 ≤ curv Q x u)
    (hp : ∀ u, u ≠ 0 → 0 < curv Q a u ∨ 0 < curv (R 0) a u) :
    ∀ᶠ z : ℝ × E in 𝓝 (0,a), z.1 ≠ 0 →
      AnalyticAt ℝ (Q + z.1^2 • R z.1) z.2 ∧
      ∀ u, u ≠ 0 → 0 < curv (Q + z.1^2 • R z.1) z.2 u := by
  let := FiniteDimensional.proper ℝ E
  let H := fun (z : ℝ × E) u => curv Q z.2 u + z.1^2 * curv (R z.1) z.2 u
  have hb : ∀ᶠ z : ℝ × E in 𝓝 (0,a), ∀ u ∈ Metric.sphere (0:E) 1,
      0 < H z u ∨ 0 < curv (R z.1) z.2 u := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro u hu
    have hu' : u ≠ 0 := by
      simp only [Metric.mem_sphere, dist_zero_right] at hu
      exact norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    have hR' := curv_cont (f := R) hR u
    rcases hp u hu' with h | h
    · have hQ' := curv_cont (f := fun _ : ℝ => Q)
        ((hQ a).comp (x := ((0:ℝ),a)) analyticAt_snd) u
      have hH : ContinuousAt (fun z : (ℝ × E) × E => H z.1 z.2) ((0,a),u) :=
        hQ'.add (((continuousAt_fst.fst).pow 2).mul hR')
      exact (hH.eventually (lt_mem_nhds (by simpa [H] using h))).mono
        fun z hz => Or.inl hz
    · exact (hR'.eventually (lt_mem_nhds h)).mono fun z hz => Or.inr hz
  filter_upwards [hb, hR.eventually_analyticAt] with z hz ha ht
  have hr : AnalyticAt ℝ (R z.1) z.2 := ha.curry_right
  refine ⟨(hQ z.2).add hr.const_smul, fun u hu => ?_⟩
  have hh : ∀ v ∈ Metric.sphere (0:E) 1, 0 < curv (Q + z.1^2 • R z.1) z.2 v := by
    intro v hv
    rw [curv_add (hQ z.2) hr]
    exact (hz v hv).elim id fun h => add_pos_of_nonneg_of_pos (hn _ _)
      (mul_pos (sq_pos_of_ne_zero ht) h)
  have hu' := norm_pos_iff.mpr hu
  have hh' := hh (‖u‖⁻¹ • u) (by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hu'.ne'])
  rw [curv_smul] at hh'
  exact pos_of_mul_pos_right hh' (sq_nonneg _)

/-- A stationary branch of the Lagrangian minimizes it strictly against
all nearby competitors for nonzero parameters of either sign. -/
theorem two_scale_strict {Q : E → ℝ} {R : ℝ → E → ℝ} {a : E}
    (hQ : ∀ x, AnalyticAt ℝ Q x)
    (hR : AnalyticAt ℝ (fun z : ℝ × E => R z.1 z.2) (0,a))
    (hn : ∀ x u, 0 ≤ curv Q x u)
    (hp : ∀ u, u ≠ 0 → 0 < curv Q a u ∨ 0 < curv (R 0) a u)
    {X : ℝ → E} (hx : Tendsto X (𝓝 0) (𝓝 a))
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u,
      fderiv ℝ Q (X t) u + t^2 * fderiv ℝ (R t) (X t) u = 0) :
    ∀ᶠ z : ℝ × E in 𝓝 (0,a), z.1 ≠ 0 → z.2 ≠ X z.1 →
      Q (X z.1) + z.1^2 * R z.1 (X z.1) < Q z.2 + z.1^2 * R z.1 z.2 := by
  let path := fun (z : ℝ × E) (s : ℝ) => X z.1 + s • (z.2 - X z.1)
  let P := fun (z : ℝ × E) => z.1 ≠ 0 →
    AnalyticAt ℝ (Q + z.1^2 • R z.1) z.2 ∧
    ∀ u, u ≠ 0 → 0 < curv (Q + z.1^2 • R z.1) z.2 u
  have hall : ∀ᶠ z : ℝ × E in 𝓝 (0,a), ∀ s ∈ Set.Icc (0:ℝ) 1, P (z.1,path z s) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    have h1 : Tendsto (fun z : (ℝ × E) × ℝ => z.1.1) (𝓝 ((0,a),s)) (𝓝 0) :=
      continuousAt_fst.fst
    have h2 : Tendsto (fun z : (ℝ × E) × ℝ => z.1.2) (𝓝 ((0,a),s)) (𝓝 a) :=
      continuousAt_fst.snd
    have h3 : Tendsto (fun z : (ℝ × E) × ℝ => z.2) (𝓝 ((0,a),s)) (𝓝 s) := continuousAt_snd
    have hpath : Tendsto (fun z : (ℝ × E) × ℝ => path z.1 z.2) (𝓝 ((0,a),s)) (𝓝 a) := by
      simpa [path, Function.comp_def] using
        (hx.comp h1).add (h3.smul (h2.sub (hx.comp h1)))
    exact (h1.prodMk_nhds hpath).eventually (two_scale_curvature hQ hR hn hp)
  have hR' := (tendsto_id.prodMk_nhds hx).eventually hR.eventually_analyticAt
  filter_upwards [hall, (continuousAt_fst (p := ((0:ℝ),a))).eventually (hd.and hR')]
    with z hz h hz0 hz1
  let f := Q + z.1^2 • R z.1
  have hr : AnalyticAt ℝ (R z.1) (X z.1) := h.2.curry_right
  let u := z.2 - X z.1
  obtain ⟨c,hc,r,hp',he⟩ := mean_value (f := f) (u := u) (x := X z.1) zero_lt_one
    (fun s hs => (hz s hs hz0).1)
  have hv := (hz c (Set.Ioo_subset_Icc_self hc) hz0).2 u (sub_ne_zero.mpr hz1)
  have h0 : fderiv ℝ f (X z.1) u = 0 := by
    rw [show f = _ from rfl, fderiv_add (hQ _).differentiableAt
      (hr.differentiableAt.const_smul _), fderiv_const_smul hr.differentiableAt]
    exact h.1 u
  rw [h0, mul_zero, sub_zero, one_smul, show X z.1 + u = z.2 by simp [u]] at he
  exact sub_pos.mp (he.symm ▸ mul_pos hp' hv : 0 < f z.2 - f (X z.1))

end CapOpt
end FlatteningBorderRank.RealExample
end
end
