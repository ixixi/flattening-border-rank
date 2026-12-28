module

public import FlatteningBorderRank.Algebra.CapConvex
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Rescaled stationarity and the limiting Jacobian -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

namespace CapOpt
variable {ι E Y V : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

def lag (L : ℝ → E → ℝ) (G : ℝ → E → ι → ℝ) (p : ℝ × (ι → ℝ)) (x : E) : ℝ :=
  L p.1 x - ∑ i, p.2 i * G p.1 x i

theorem lag_analytic {L : ℝ → E → ℝ} {G : ℝ → E → ι → ℝ} {p : ℝ × (ι → ℝ)} {a : E}
    (hL : AnalyticAt ℝ (fun z : ℝ × E => L z.1 z.2) (p.1,a))
    (hG : ∀ i, AnalyticAt ℝ (fun z : ℝ × E => G z.1 z.2 i) (p.1,a)) :
    AnalyticAt ℝ (fun z : (ℝ × (ι → ℝ)) × E => lag L G z.1 z.2) (p,a) := by
  have ht : AnalyticAt ℝ (fun z : (ℝ × (ι → ℝ)) × E => z.1.1) (p,a) :=
    analyticAt_fst.comp analyticAt_fst
  apply (hL.comp₂ ht analyticAt_snd).fun_sub
  apply Finset.analyticAt_fun_sum
  intro i _
  have hη : AnalyticAt ℝ (fun z : (ℝ × (ι → ℝ)) × E => z.1.2 i) (p,a) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  exact hη.fun_mul ((hG i).comp₂ ht analyticAt_snd)

theorem lag_gradient {L : ℝ → E → ℝ} {G : ℝ → E → ι → ℝ} {t : ℝ} {x : E}
    (hL : AnalyticAt ℝ (L t) x)
    (hG : ∀ i, AnalyticAt ℝ (fun y => G t y i) x) (η : ι → ℝ) (u : E) :
    fderiv ℝ (lag L G (t,η)) x u =
      fderiv ℝ (L t) x u - ∑ i, η i * fderiv ℝ (fun y => G t y i) x u := by
  have h (i : ι) (_ : i ∈ univ) : DifferentiableAt ℝ (fun y => η i * G t y i) x :=
    (hG i).differentiableAt.const_mul _
  unfold lag
  rw [fderiv_fun_sub hL.differentiableAt (DifferentiableAt.fun_sum h), fderiv_fun_sum h]
  let ev := ContinuousLinearMap.apply ℝ ℝ u
  change ev (_ - _) = _
  rw [map_sub, map_sum]
  change fderiv ℝ (L t) x u - ∑ i, fderiv ℝ (fun y => η i * G t y i) x u = _
  congr 1
  exact sum_congr rfl fun i _ => by rw [fderiv_const_mul (hG i).differentiableAt]; rfl

theorem lag_variation {L : ℝ → E → ℝ} {G : ℝ → E → ι → ℝ} {t : ℝ} {x : E}
    (hL : AnalyticAt ℝ (L t) x)
    (hG : ∀ i, AnalyticAt ℝ (fun y => G t y i) x)
    (η β : ι → ℝ) (u v : E) :
    HasDerivAt (fun r : ℝ => fderiv ℝ (lag L G (t,η + r • β)) (x + r • u) v)
      (fderiv ℝ (fderiv ℝ (lag L G (t,η))) x u v -
        ∑ i, β i * fderiv ℝ (fun y => G t y i) x v) 0 := by
  have ha : AnalyticAt ℝ (lag L G (t,η)) x :=
    hL.fun_sub (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul (hG i))
  have hd := (deriv_line_zero ha.fderiv u).clm_apply (hasDerivAt_const 0 v)
  have hb (i : ι) (_ : i ∈ univ) := (((deriv_line_zero (hG i).fderiv u).clm_apply
    (hasDerivAt_const 0 v)).const_mul (β i))
  have hh := hd.fun_sub ((hasDerivAt_id' (0:ℝ)).fun_mul (HasDerivAt.fun_sum hb))
  simp only [zero_mul, add_zero, one_mul, zero_smul, map_zero] at hh
  apply hh.congr_of_eventuallyEq
  have ht : Tendsto (fun r : ℝ => x + r • u) (𝓝 0) (𝓝 x) :=
    by simpa using (line_deriv x u 0).continuousAt.tendsto
  filter_upwards [ht.eventually (hL.eventually_analyticAt.and
    (eventually_all.mpr fun i => (hG i).eventually_analyticAt))] with r h
  rw [lag_gradient h.1 h.2, lag_gradient h.1 h.2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, sum_add_distrib,
    mul_sum]
  ring

theorem split_zero {f : ℝ → Y × V} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun r => (f r).1) 0 0 ∧ HasDerivAt (fun r => (f r).2) 0 0 :=
  ⟨(ContinuousLinearMap.fst ℝ Y V).hasFDerivAt.comp_hasDerivAt 0 h,
   (ContinuousLinearMap.snd ℝ Y V).hasFDerivAt.comp_hasDerivAt 0 h⟩

theorem eval_zero {f : ℝ → E →L[ℝ] ℝ} (h : HasDerivAt f 0 0) (u : E) :
    HasDerivAt (fun r => (f r) u) 0 0 := by
  simpa using h.clm_apply (hasDerivAt_const 0 u)

/-- The parameter is unchanged. The node equation has been divided by
the square of the parameter before passing to the limiting point. -/
def equations (Q : Y × V → ℝ) (L : ℝ → Y × V → ℝ) (G : ℝ → Y × V → ι → ℝ)
    (z : (ℝ × (ι → ℝ)) × Y × V) :
    (ℝ × (ι → ℝ)) × (Y →L[ℝ] ℝ) × (V →L[ℝ] ℝ) :=
  ((z.1.1, G z.1.1 z.2),
    (fderiv ℝ (lag L G z.1) z.2).comp (ContinuousLinearMap.inl ℝ Y V),
    (fderiv ℝ Q z.2 + z.1.1^2 • fderiv ℝ (lag L G z.1) z.2).comp
      (ContinuousLinearMap.inr ℝ Y V))

variable {Q : Y × V → ℝ} {L : ℝ → Y × V → ℝ} {G : ℝ → Y × V → ι → ℝ}
  {a : Y × V} {η : ι → ℝ}

theorem equations_analytic (hQ : AnalyticAt ℝ Q a)
    (hL : AnalyticAt ℝ (fun z : ℝ × Y × V => L z.1 z.2) (0,a))
    (hG : ∀ i, AnalyticAt ℝ (fun z : ℝ × Y × V => G z.1 z.2 i) (0,a)) :
    AnalyticAt ℝ (equations Q L G) ((0,η),a) := by
  let p := (((0:ℝ),η),a)
  have ht : AnalyticAt ℝ (fun z : (ℝ × (ι → ℝ)) × Y × V => z.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have hg : AnalyticAt ℝ (fun z : (ℝ × (ι → ℝ)) × Y × V => G z.1.1 z.2) p :=
    AnalyticAt.pi (fun i => (hG i).comp₂ ht analyticAt_snd)
  have hl := partial_analytic (f := lag L G) (p := p) (lag_analytic hL hG)
  have hq : AnalyticAt ℝ (fun z : (ℝ × (ι → ℝ)) × Y × V => fderiv ℝ Q z.2) p :=
    hQ.fderiv.comp analyticAt_snd
  let DL := (ContinuousLinearMap.compL ℝ Y (Y × V) ℝ).flip (ContinuousLinearMap.inl ℝ Y V)
  let DR := (ContinuousLinearMap.compL ℝ V (Y × V) ℝ).flip (ContinuousLinearMap.inr ℝ Y V)
  exact (ht.prod hg).prod (((DL.analyticAt _).comp hl).prod
    ((DR.analyticAt _).comp (hq.fun_add ((ht.fun_pow 2).fun_smul hl))))

theorem eq_curv {h : Y × V} (hQ : AnalyticAt ℝ Q a)
    (hy : ∀ x y, fderiv ℝ Q x (y,0) = 0)
    (hz : HasDerivAt (fun r : ℝ => fderiv ℝ Q (a + r • h) (0,h.2)) 0 0) :
    curv Q a h = 0 := by
  have hd := (deriv_line_zero hQ.fderiv h).clm_apply (hasDerivAt_const (0:ℝ) h)
  simp only [map_zero, add_zero] at hd
  have he (x : Y × V) : fderiv ℝ Q x h = fderiv ℝ Q x (0,h.2) := by
    calc
      _ = fderiv ℝ Q x ((h.1,0) + (0,h.2)) := by simp
      _ = _ := by rw [map_add, hy, zero_add]
  exact hd.unique (hz.congr_of_eventuallyEq (Eventually.of_forall fun r => he _))

/-- Test a vector in the kernel first against its error component, then
against its node component. Independence eliminates the remaining multiplier. -/
theorem equations_kernel (hQ : AnalyticAt ℝ Q a)
    (hL : AnalyticAt ℝ (fun z : ℝ × Y × V => L z.1 z.2) (0,a))
    (hG : ∀ i, AnalyticAt ℝ (fun z : ℝ × Y × V => G z.1 z.2 i) (0,a))
    (hy : ∀ x y, fderiv ℝ Q x (y,0) = 0)
    (hq : ∀ h : Y × V, h.2 ≠ 0 → 0 < curv Q a h)
    (hl : ∀ y, y ≠ 0 → 0 < curv (lag L G (0,η)) a (y,0))
    (hind : ∀ b : ι → ℝ, (∀ y, (∑ i, b i * fderiv ℝ
      (fun x => G 0 x i) a (y,0)) = 0) → b = 0) :
    ∀ w, fderiv ℝ (equations Q L G) ((0,η),a) w = 0 → w = 0 := by
  rintro ⟨⟨t,b⟩,h⟩ hw
  have hd := deriv_line_zero (equations_analytic (η := η) hQ hL hG) ((t,b),h)
  rw [hw] at hd
  obtain ⟨ht, hg⟩ := split_zero (split_zero hd).1
  obtain ⟨hu, hv⟩ := split_zero (split_zero hd).2
  have ht' : t = 0 := (line_deriv 0 t 0).unique ht
  subst t
  have hq' := eval_zero hv h.2
  simp only [equations, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
    add_zero, zero_pow (by decide : 2 ≠ 0), zero_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] at hq' hg hu
  have hv' : h.2 = 0 := by
    by_contra hne
    exact (hq h hne).ne' (eq_curv hQ hy hq')
  have hg' (i : ι) : fderiv ℝ (fun x => G 0 x i) a h = 0 :=
    (deriv_line_zero (f := fun x => G 0 x i) (hG i).curry_right h).unique
      (hasDerivAt_pi.mp hg i)
  have he (r : ℝ) : ((0:ℝ),η) + r • ((0:ℝ),b) = ((0:ℝ),η + r • b) := by
    ext <;> simp
  simp only [he] at hu
  have hr (y : Y) :=
    (lag_variation (L := L) (G := G) (t := 0) (x := a)
      hL.curry_right (fun i => (hG i).curry_right) η b h (y,0)).unique (eval_zero hu y)
  have hh : h = 0 := by
    rcases h with ⟨u,v⟩
    change v = 0 at hv'
    subst v
    by_cases h0 : u = 0
    · subst u; rfl
    have hh := hr u
    simp only [hg', mul_zero, sum_const_zero, sub_zero] at hh
    exact ((hl u h0).ne' hh).elim
  subst h
  have hb : b = 0 := by
    apply hind b
    intro y
    specialize hr y
    simpa using hr
  subst b
  rfl

end CapOpt
end FlatteningBorderRank.RealExample
end
end
