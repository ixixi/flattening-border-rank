module

public import FlatteningBorderRank.Algebra.CapStationary

/-! # An analytic branch with strict comparison for two-scale minimization -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

namespace CapOpt

variable {ι Y V : Type} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Sufficient conditions on the base point. The multiplier represents
the constraints selected for the implicit system. -/
structure Regular (Q : Y × V → ℝ) (L : ℝ → Y × V → ℝ)
    (G : ℝ → Y × V → ι → ℝ) (a : Y × V) (η : ι → ℝ) : Prop where
  leading : ∀ x, AnalyticAt ℝ Q x
  correction : AnalyticAt ℝ (fun z : ℝ × Y × V => L z.1 z.2) (0,a)
  constraints : ∀ i, AnalyticAt ℝ (fun z : ℝ × Y × V => G z.1 z.2 i) (0,a)
  active : G 0 a = 0
  positive : ∀ i, 0 < η i
  independent : ∀ b : ι → ℝ, (∀ y, (∑ i, b i * fderiv ℝ
    (fun x => G 0 x i) a (y,0)) = 0) → b = 0
  constant : ∀ x y, fderiv ℝ Q x (y,0) = 0
  critical : fderiv ℝ Q a = 0
  nonneg : ∀ x u, 0 ≤ curv Q x u
  definite : ∀ h : Y × V, h.2 ≠ 0 → 0 < curv Q a h
  stationary : ∀ y, fderiv ℝ (lag L G (0,η)) a (y,0) = 0
  curvature : ∀ y, y ≠ 0 → 0 < curv (lag L G (0,η)) a (y,0)

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]
  {Q : Y × V → ℝ} {L : ℝ → Y × V → ℝ} {G : ℝ → Y × V → ι → ℝ}
  {a : Y × V} {η : ι → ℝ}

theorem Regular.solve (h : Regular Q L G a η) :
    ∃ (X : ℝ → Y × V) (μ : ℝ → ι → ℝ),
      AnalyticAt ℝ X 0 ∧ X 0 = a ∧ AnalyticAt ℝ μ 0 ∧ μ 0 = η ∧
      ∀ᶠ t in 𝓝 (0:ℝ), G t (X t) = 0 ∧ ∀ u,
        fderiv ℝ Q (X t) u + t^2 * fderiv ℝ (lag L G (t,μ t)) (X t) u = 0 := by
  have h0 : equations Q L G ((0,η),a) = 0 := by
    apply Prod.ext
    · exact Prod.ext rfl h.active
    apply Prod.ext
    · exact ContinuousLinearMap.ext fun y => h.stationary y
    · simp [equations, h.critical]
  obtain ⟨f,hf,hb,hr⟩ := rightInverse (f := equations Q L G) (a := ((0,η),a))
    (by simp only [Module.finrank_prod, dual_dim])
    (equations_analytic (h.leading a) h.correction h.constraints)
    (equations_kernel (h.leading a) h.correction h.constraints h.constant h.definite
      h.curvature h.independent)
  rw [h0] at hf hb hr
  let B := fun t : ℝ => (((t,(0 : ι → ℝ))),((0 : Y →L[ℝ] ℝ),(0 : V →L[ℝ] ℝ)))
  have hB : AnalyticAt ℝ B 0 :=
    (analyticAt_id.prod analyticAt_const).prod analyticAt_const
  have hA := hf.comp_of_eq hB (show B 0 = 0 by rfl)
  have hA0 : (f ∘ B) 0 = ((0,η),a) := hb
  refine ⟨fun t => ((f ∘ B) t).2, fun t => ((f ∘ B) t).1.2, analyticAt_snd.comp hA,
    congrArg Prod.snd hA0, analyticAt_snd.comp (analyticAt_fst.comp hA),
    congrArg (fun z => z.1.2) hA0, ?_⟩
  have ht : Tendsto B (𝓝 0) (𝓝 0) := hB.continuousAt
  filter_upwards [ht.eventually hr] with t he
  let z := (f ∘ B) t
  change equations Q L G z = B t at he
  have he' : z.1.1 = t := congrArg (fun p => p.1.1) he
  have hg : G z.1.1 z.2 = 0 := congrArg (fun p => p.1.2) he
  refine ⟨by rw [he'] at hg; exact hg, ?_⟩
  rintro ⟨y,v⟩
  have hy : fderiv ℝ (lag L G z.1) z.2 (y,0) = 0 :=
    congrArg (fun p => p.2.1 y) he
  have hv : fderiv ℝ Q z.2 (0,v) + z.1.1^2 * fderiv ℝ (lag L G z.1) z.2 (0,v) = 0 :=
    congrArg (fun p => p.2.2 v) he
  change fderiv ℝ Q z.2 (y,v) + t^2 * fderiv ℝ (lag L G (t,z.1.2)) z.2 (y,v) = 0
  rw [← he', Prod.mk.eta, show (y,v) = (y,0) + (0,v) by simp, map_add, map_add,
    h.constant, hy, zero_add, zero_add]
  exact hv

theorem Regular.minimum (h : Regular Q L G a η) :
    ∃ (X : ℝ → Y × V) (μ : ℝ → ι → ℝ),
      AnalyticAt ℝ X 0 ∧ X 0 = a ∧ AnalyticAt ℝ μ 0 ∧ μ 0 = η ∧
      (∀ᶠ t in 𝓝 (0:ℝ), G t (X t) = 0 ∧ ∀ u,
        fderiv ℝ Q (X t) u + t^2 * fderiv ℝ (lag L G (t,μ t)) (X t) u = 0) ∧
      ∀ᶠ z : ℝ × Y × V in 𝓝 (0,a), z.1 ≠ 0 → (∀ i, 0 ≤ G z.1 z.2 i) →
        z.2 ≠ X z.1 →
        Q (X z.1) + z.1^2 * L z.1 (X z.1) < Q z.2 + z.1^2 * L z.1 z.2 := by
  obtain ⟨X, μ, hX, hx, hμ, hm, hd⟩ := h.solve
  refine ⟨X,μ,hX,hx,hμ,hm,hd,?_⟩
  let R := fun (t : ℝ) => lag L G (t,μ t)
  have hR : AnalyticAt ℝ (fun z : ℝ × Y × V => R z.1 z.2) (0,a) := by
    have H := lag_analytic (p := ((0:ℝ),μ 0)) h.correction h.constraints
    have hm' : AnalyticAt ℝ (fun z : ℝ × Y × V => μ z.1) (0,a) :=
      hμ.comp_of_eq analyticAt_fst rfl
    exact H.comp₂ (x := ((0:ℝ),a)) (analyticAt_fst.prod hm') analyticAt_snd
  have hp (u : Y × V) (hu : u ≠ 0) : 0 < curv Q a u ∨ 0 < curv (R 0) a u := by
    rcases u with ⟨y,v⟩
    by_cases hv : v = 0
    · subst v
      right
      unfold R
      rw [hm]
      exact h.curvature y (by rintro rfl; exact hu rfl)
    exact Or.inl (h.definite _ hv)
  have hx' := hX.continuousAt.tendsto
  rw [hx] at hx'
  have hs := two_scale_strict h.leading hR h.nonneg hp hx' (hd.mono fun _ hz => hz.2)
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < μ t i := by
    apply eventually_all.mpr
    intro i
    have h' : ContinuousAt (fun t => μ t i) 0 := (continuous_apply i).continuousAt.comp hμ.continuousAt
    exact h'.eventually (lt_mem_nhds (by change 0 < μ 0 i; rw [hm]; exact h.positive i))
  filter_upwards [hs, (continuousAt_fst (p := ((0:ℝ),a))).eventually (hd.and hpos)]
    with z hz he ht hg hn
  have hh := hz ht hn
  simp only [R, lag, he.1, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero] at hh
  exact hh.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sum_nonneg fun i _ => mul_nonneg (he.2 i).le (hg i))) (sq_nonneg _)))

end CapOpt
end FlatteningBorderRank.RealExample
end
end
