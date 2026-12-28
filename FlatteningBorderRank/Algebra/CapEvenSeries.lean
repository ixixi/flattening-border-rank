module

public import FlatteningBorderRank.Algebra.CapQuadratic

/-! # Descent of an even real analytic germ along squaring -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

namespace CapOpt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Keeping the even powers defines a convergent series on a two-sided
neighborhood of the origin in the squared parameter. -/
theorem even_series {f : ℝ → E} (hf : AnalyticAt ℝ f 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), f (-t) = f t) :
    ∃ F : ℝ → E, AnalyticAt ℝ F 0 ∧ F 0 = f 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), F (t^2) = f t := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨p,hp⟩ := hf
  let q : FormalMultilinearSeries ℝ ℝ E := fun n =>
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (p.coeff (2*n))
  have hq (n : ℕ) : q.coeff n = p.coeff (2*n) := by
    change ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (p.coeff (2*n)) 1 = _
    simp
  let F := fun s : ℝ => ∑' n, s^n • q.coeff n
  have h : ∀ᶠ t in 𝓝 (0:ℝ), HasSum (fun n => t^n • p.coeff n) (f t) := by
    simpa using hasFPowerSeriesAt_iff.mp hp
  have heven {t : ℝ} (ht : HasSum (fun n => t^n • p.coeff n) (f t)) :
      HasSum (fun n => t^(2*n) • p.coeff (2*n)) (F (t^2)) := by
    have hs := ht.summable.comp_injective (i := fun n : ℕ => 2*n) (by intro i j hij; dsimp at hij; omega)
    simpa only [Function.comp_def,F,hq,pow_mul] using hs.hasSum
  have ha : AnalyticAt ℝ F 0 := by
    refine ⟨q, hasFPowerSeriesAt_iff.mpr ?_⟩
    have hs : Tendsto (fun s : ℝ => Real.sqrt |s|) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.comp continuous_abs).continuousAt
        (x := (0:ℝ)) |>.tendsto
    filter_upwards [hs.eventually h] with s h'
    rw [zero_add]
    apply Summable.hasSum
    apply Summable.of_norm_bounded (heven h').summable.norm
    intro n
    simp [hq, norm_smul, pow_mul, Real.sq_sqrt (abs_nonneg _)]
  have hval : ∀ᶠ t in 𝓝 (0:ℝ), F (t^2) = f t := by
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    filter_upwards [h, hn.eventually h, he] with t h₁ h₂ h₃
    let B := ∑' n, t^(2*n+1) • p.coeff (2*n+1)
    have ho : HasSum (fun n => t^(2*n+1) • p.coeff (2*n+1)) B :=
      (h₁.summable.comp_injective (i := fun n : ℕ => 2*n+1) (by intro i j hij; dsimp at hij; omega)).hasSum
    have ho' : HasSum (fun n => (-t)^(2*n+1) • p.coeff (2*n+1)) (-B) := by
      simpa [pow_add, pow_mul] using ho.neg
    have e₁ := h₁.unique ((heven h₁).even_add_odd ho)
    have e₂ := h₂.unique ((heven h₂).even_add_odd ho')
    rw [h₃,neg_sq,e₁] at e₂
    have hz : B = 0 := by
      have hh : (2:ℝ) • B = 0 := by
        rw [two_smul, add_eq_zero_iff_eq_neg]
        exact add_left_cancel e₂
      exact (smul_eq_zero.mp hh).resolve_left two_ne_zero
    simpa [hz] using e₁.symm
  exact ⟨F,ha,by simpa using hval.self_of_nhds,hval⟩

end CapOpt
end FlatteningBorderRank.RealExample
end
end
