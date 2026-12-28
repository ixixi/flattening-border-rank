module

public import FlatteningBorderRank.Algebra.CapCoefficients

/-! # Derivatives of the optimal low layers -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology CapOpt

variable {d k : ℕ}

theorem capL_eps (hk : 2 ≤ k) (hkd : k < d) (e : Fin k → ℝ) :
    fderiv ℝ (capL d k 0) (optNodes k,0) (0,e,0) =
      ↑(d.choose (k+1)) * V k * e ⟨k-1,by omega⟩ := by
  have hi := node_injective (optNodes_den hk)
  have ha : AnalyticAt ℝ (fun x => capL d k 0 x) (optNodes k,0) :=
    (capL_analytic (x := (optNodes k,0)) d 0 hi (by simp)).comp
      (show AnalyticAt ℝ (fun z : CapVars k => ((0:ℝ),z)) (optNodes k,0)
        from analyticAt_const.prod analyticAt_id)
  have h := deriv_line_zero ha ((0,e,0) : CapVars k)
  let m : Fin k := ⟨k-1,by omega⟩
  have he := ((((hasDerivAt_id' (0:ℝ)).mul_const (e m)).const_add 1).const_mul
    (d.choose (k+1) : ℝ)).mul_const (V k)
  have hh (s : ℝ) : (optNodes k, (0 : (Fin k → ℝ) × ℝ)) + s • ((0,e,0) : CapVars k) =
      (optNodes k,s • e,0) := by simp
  simp only [hh, capL_zero_eps hk hkd hi, optNodes_center hk,
    zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, add_zero,
    capCenter_eq (optNodes_center hk), optNodes_sq hk, Pi.smul_apply, smul_eq_mul] at h
  exact (h.unique he).trans (by dsimp only [m]; ring)

theorem capG_eps (hk : 2 ≤ k) (d : ℕ) (e : Fin k → ℝ) {i : Fin k} (hact : capActive i) :
    fderiv ℝ (fun x => capG d k 0 x i) (optNodes k,0) (0,e,0) = -e ⟨k-1,by omega⟩ := by
  have hi := node_injective (optNodes_den hk)
  have ha : AnalyticAt ℝ (fun x => capG d k 0 x i) (optNodes k,0) :=
    (capG_analytic (x := (optNodes k,0)) d 0 hi (by simp) i).comp₂
      analyticAt_const analyticAt_id
  have h := deriv_line_zero ha ((0,e,0) : CapVars k)
  let m : Fin k := ⟨k-1,by omega⟩
  have he := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
    (((hasDerivAt_id' (0:ℝ)).mul_const (e m)).const_add 1 |>.mul_const
      (nodeDen (optNodes k) i)⁻¹ |>.pow 2)).div_const 2
  have hh (s : ℝ) : (optNodes k, (0 : (Fin k → ℝ) × ℝ)) + s • ((0,e,0) : CapVars k) =
      (optNodes k,s • e,0) := by simp
  simp only [hh, capG_zero_eps hk d hi, Pi.smul_apply, smul_eq_mul] at h
  refine (h.unique he).trans ?_
  dsimp only [m]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ((capActive_iff hk i).mp hact)
    with h' | h' <;> rw [h'] <;> norm_num <;> ring

namespace CapBranch
variable (B : CapBranch d k)

theorem eps_deriv (hk : 2 ≤ k) (hkd : k < d) (i : Fin k) :
    (deriv B.X 0).2.1 i =
      if i.val = k-1 then
        -(↑(d.choose (k+1)) * V k + capMass d k) / (2 * ↑(d.choose (k-1))) else 0 := by
  let e : Fin k → ℝ := Pi.single i 1
  let m : Fin k := ⟨k-1,by omega⟩
  have hg (j : Fin k) :
      B.η 0 j * fderiv ℝ (fun x => capG d k 0 x j) (optNodes k,0) (0,e,0) =
      B.η 0 j * (-e m) := by
    by_cases hj : capActive j
    · rw [capG_eps hk d e hj]
    rw [B.inactive j hj, zero_mul, zero_mul]
  have h := B.gradient_limit hk (0,e,0)
  simp only [capL_eps hk hkd, hg, ← sum_mul, B.mass hk, (capQ_grad d _ _).1, mul_zero, add_zero] at h
  have hs (f : Fin k → ℝ) : ∑ j, f j * e j = f i := by simp [e, Pi.single_apply]
  rw [hs (fun j => ↑(d.choose j.val) * 2 * (deriv B.X 0).2.1 j)] at h
  have hn : 0 < (d.choose i.val : ℝ) := by
    exact_mod_cast Nat.choose_pos (show i.val ≤ d by omega)
  change ↑(d.choose (k+1)) * V k * e m - _ = _ at h
  split
  · next he =>
    have he' : m = i := Fin.ext he.symm
    have hm : e m = 1 := by simp [he', e]
    rw [hm, he] at h
    rw [he] at hn
    rw [eq_div_iff (by positivity : (2:ℝ) * ↑(d.choose (k-1)) ≠ 0)]
    linarith
  · next he =>
    have hm : e m = 0 := by
      have hn' : m ≠ i := fun h => he (congrArg Fin.val h.symm)
      simp [e, hn']
    rw [hm] at h
    apply mul_left_cancel₀ hn.ne'
    linarith

theorem quadratic_cost (hk : 2 ≤ k) (hkd : k < d) :
    capQ d k (deriv B.X 0) =
      (↑(d.choose (k+1)) * V k + capMass d k)^2 / (4 * ↑(d.choose (k-1))) := by
  rw [capQ, B.phase_deriv, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    sum_eq_single (⟨k-1,by omega⟩ : Fin k)]
  · have hn : 0 < (d.choose (k-1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k-1 ≤ d by omega)
    simp only [B.eps_deriv hk hkd, ite_true]
    field_simp
    ring
  · intro j _ hj
    simp [B.eps_deriv hk hkd, show j.val ≠ k-1 from fun h => hj (Fin.ext h)]
  · simp

end CapBranch

end FlatteningBorderRank.RealExample
end
end
