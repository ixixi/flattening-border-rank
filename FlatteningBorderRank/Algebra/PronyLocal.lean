module

public import FlatteningBorderRank.Algebra.CapMovingPowers
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # A full moment coordinate system at simple real nodes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

open Polynomial
variable {k : ℕ}

abbrev PronyData (k : ℕ) := (Fin k → ℝ) × (Fin k → ℝ)

def pronyMap (k : ℕ) (p : PronyData k) (m : Fin (2*k)) : ℝ :=
  ∑ j, p.1 j * p.2 j ^ m.val

theorem pronyMap_analytic (p : PronyData k) : AnalyticAt ℝ (pronyMap k) p := by
  apply AnalyticAt.pi
  intro m
  let P (j : Fin k) : (Fin k → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact Finset.analyticAt_fun_sum univ fun j _ =>
    (((P j).analyticAt _).comp analyticAt_fst).fun_mul
      ((((P j).analyticAt _).comp analyticAt_snd).fun_pow m.val)

theorem pronyMap_test (p v : PronyData k) (h : fderiv ℝ (pronyMap k) p v = 0)
    (q : ℝ[X]) (hq : q.natDegree < 2*k) :
    ∑ j, (v.1 j * q.eval (p.2 j) + p.1 j * (q.derivative.eval (p.2 j) * v.2 j)) = 0 := by
  let A (t : ℝ) := p + t • v
  let F (t : ℝ) := ∑ j, (A t).1 j * q.eval ((A t).2 j)
  have hl (m : Fin (2*k)) : HasDerivAt (fun t => q.coeff m.val * pronyMap k (A t) m) 0 0 := by
    let P : (Fin (2*k) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj m
    have he := (P.hasFDerivAt.comp_hasDerivAt 0 (CapOpt.deriv_line_zero (pronyMap_analytic p) v))
    rw [h,map_zero] at he
    simpa only [mul_zero] using! he.const_mul (q.coeff m.val)
  have hu : F = fun t => ∑ m : Fin (2*k), q.coeff m.val * pronyMap k (A t) m := by
    funext t
    simp only [F,pronyMap,eval_eq_sum_range' hq,← Fin.sum_univ_eq_sum_range,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have ht : HasDerivAt F 0 0 := by
    rw [hu]
    simpa only [sum_const_zero] using HasDerivAt.fun_sum (u := univ) (fun m _ => hl m)
  refine HasDerivAt.unique (HasDerivAt.fun_sum (u := univ) (A := fun j t =>
    (A t).1 j * q.eval ((A t).2 j)) (fun j _ => ?_)) ht
  have hd₁ : HasDerivAt (fun t => (A t).1 j) (v.1 j) 0 := by
    simpa [A] using ((hasDerivAt_id' (0:ℝ)).mul_const (v.1 j)).const_add (p.1 j)
  have hd₂ : HasDerivAt (fun t => (A t).2 j) (v.2 j) 0 := by
    simpa [A] using ((hasDerivAt_id' (0:ℝ)).mul_const (v.2 j)).const_add (p.2 j)
  simpa [A] using! hd₁.mul ((q.hasDerivAt ((A 0).2 j)).comp 0 hd₂)

theorem pronyMap_kernel (p : PronyData k) (hp : ∀ j, p.1 j ≠ 0)
    (hx : Function.Injective p.2) (v : PronyData k) (h : fderiv ℝ (pronyMap k) p v = 0) : v = 0 := by
  have ht (i : Fin k) : v.2 i = 0 ∧ v.1 i = 0 := by
    let B : ℝ[X] := ∏ j ∈ univ.erase i, (X - C (p.2 j))
    have hb : B.natDegree ≤ k-1 := by
      simp [B,card_erase_of_mem (mem_univ i)]
    have he (x : ℝ) : B.eval x = ∏ j ∈ univ.erase i, (x-p.2 j) := by
      rw [← coe_evalRingHom,show B = _ from rfl,map_prod]
      simp
    have hi : B.eval (p.2 i) ≠ 0 := by
      rw [he]
      exact prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm)
    have hz (j : Fin k) (hj : j ≠ i) : B.eval (p.2 j) = 0 := by
      rw [he]
      exact prod_eq_zero (f := fun l => p.2 j - p.2 l) (mem_erase.mpr ⟨hj,mem_univ _⟩) (sub_self _)
    have hk := i.isLt
    have hd : (B^2).natDegree ≤ 2*(k-1) := by rw [natDegree_pow]; omega
    have h₁ := pronyMap_test p v h ((X-C (p.2 i))*B^2) ((natDegree_mul_le).trans_lt
      (by rw [natDegree_X_sub_C];omega))
    rw [sum_eq_single_of_mem i (mem_univ _) (by
      intro j _ hj; simp [derivative_mul,derivative_pow,hz j hj])] at h₁
    simp [derivative_mul,derivative_pow,hi,hp i] at h₁
    have h₂ := pronyMap_test p v h (B^2) (by omega)
    rw [sum_eq_single_of_mem i (mem_univ _) (by
      intro j _ hj; simp [derivative_pow,hz j hj])] at h₂
    simp [hi,h₁] at h₂
    exact ⟨h₁,h₂⟩
  exact Prod.ext (funext fun i => (ht i).2) (funext fun i => (ht i).1)

/-- The last moments are independent local coordinates when the first moments are fixed. -/
theorem pronyMap_inverse (p : PronyData k) (hp : ∀ j, p.1 j ≠ 0)
    (hx : Function.Injective p.2) :
    ∃ g : (Fin (2*k) → ℝ) → PronyData k, AnalyticAt ℝ g (pronyMap k p) ∧
      g (pronyMap k p) = p ∧ (∀ᶠ y in 𝓝 (pronyMap k p), pronyMap k (g y) = y) ∧
      ∀ᶠ q in 𝓝 p, g (pronyMap k q) = q := by
  let D := (fderiv ℝ (pronyMap k) p).toLinearMap
  have hi : Function.Injective D := by
    intro u v h
    exact sub_eq_zero.mp (pronyMap_kernel p hp hx (u-v) (by rw [map_sub]; exact sub_eq_zero.mpr h))
  have hd : Module.finrank ℝ (PronyData k) = Module.finrank ℝ (Fin (2*k) → ℝ) := by
    rw [Module.finrank_prod]
    simp [two_mul]
  let i := (LinearEquiv.ofBijective D ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩).toContinuousLinearEquiv
  have hf : HasStrictFDerivAt (pronyMap k) i.toContinuousLinearMap p :=
    (pronyMap_analytic p).hasStrictFDerivAt
  let R := hf.toOpenPartialHomeomorph (pronyMap k)
  have hs : p ∈ R.source := hf.mem_toOpenPartialHomeomorph_source
  refine ⟨R.symm,R.analyticAt_symm' (i := i) hs (pronyMap_analytic p) rfl,R.left_inv hs,?_,?_⟩
  · exact (R.open_target.eventually_mem (R.map_source hs)).mono fun y hy => R.right_inv hy
  · exact (R.open_source.eventually_mem hs).mono fun z hz => R.left_inv hz

end FlatteningBorderRank.RealExample
