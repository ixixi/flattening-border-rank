module

public import FlatteningBorderRank.Algebra.CapPhase
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Analyticity of the regular finite-cap coordinates -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial
open scoped ContDiff

variable {k : ℕ} {x : CapVars k}

/-- All the coefficients of a Lagrange polynomial vary analytically off
the node diagonals. -/
theorem capBasis_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : E → Fin k → ℝ} {z : E} (hY : ∀ j, ContDiffAt ℝ ω (fun u => Y u j) z)
    (hi : Function.Injective (Y z)) (j : Fin k) (m : ℕ) :
    ContDiffAt ℝ ω (fun u => (Lagrange.basis univ (Y u) j).coeff m) z := by
  unfold Lagrange.basis
  have aux (s : Finset (Fin k)) (hj : j ∉ s) (r : ℕ) :
      ContDiffAt ℝ ω (fun u =>
        (∏ i ∈ s, Lagrange.basisDivisor (Y u j) (Y u i)).coeff r) z := by
    induction s using Finset.induction_on generalizing r with
    | empty => simp only [prod_empty]; exact contDiffAt_const
    | @insert i s his ih =>
      obtain ⟨hji, hjs⟩ := not_or.mp (fun h => hj (mem_insert.mpr h))
      have hD := ((hY j).sub (hY i)).inv (sub_ne_zero.mpr (hi.ne hji))
      simp only [prod_insert his, Lagrange.basisDivisor, mul_assoc, coeff_C_mul]
      refine hD.mul ?_
      cases r with
      | zero =>
        simp only [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_zero]
        exact contDiffAt_const.sub ((hY i).mul (ih hjs 0))
      | succ r =>
        simp only [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul]
        exact (ih hjs r).sub ((hY i).mul (ih hjs (r+1)))
  exact aux _ (notMem_erase _ _) m

theorem capPhase_analytic (t : ℝ) (hp : |x.2.2| < 1) (m : ℕ) :
    ContDiffAt ℝ ω (fun z : ℝ × CapVars k => capPhase k z.2.2.2 m) (t,x) := by
  have hr : ContDiffAt ℝ ω (fun z : ℝ × CapVars k => Real.sqrt (1-z.2.2.2^2)) (t,x) := by
    apply ContDiffAt.sqrt
    · fun_prop
    · dsimp
      nlinarith only [mul_self_lt_mul_self (abs_nonneg _) hp, sq_abs x.2.2]
  unfold capPhase
  dsimp only
  split_ifs <;> fun_prop

theorem capLow_analytic (t : ℝ) (hp : |x.2.2| < 1) (m : ℕ) :
    ContDiffAt ℝ ω (fun z : ℝ × CapVars k => capLow k z.2 m) (t,x) := by
  unfold capLow
  refine (capPhase_analytic t hp m).add ?_
  split_ifs <;> fun_prop

theorem capWeight_analytic (t : ℝ) (hi : Function.Injective x.1) (hp : |x.2.2| < 1)
    (j : Fin k) :
    ContDiffAt ℝ ω (fun z : ℝ × CapVars k => capWeight k z.1 z.2 j) (t,x) := by
  unfold capWeight scaledWeight
  refine ContDiffAt.sum fun m _ => ((capLow_analytic t hp m).mul ?_).mul (by fun_prop)
  exact capBasis_coeff (Y := fun z : ℝ × CapVars k => capCenter z.2.1)
    (by intro i; unfold capCenter; fun_prop) (capCenter_inj hi) j m

theorem capHigh_analytic (t : ℝ) (hi : Function.Injective x.1) (hp : |x.2.2| < 1)
    (m : ℕ) :
    ContDiffAt ℝ ω (fun z : ℝ × CapVars k => capHigh k z.1 z.2 m) (t,x) := by
  unfold capHigh
  split_ifs
  · refine ContDiffAt.sum fun j _ => ContDiffAt.mul ?_ (by unfold capCenter; fun_prop)
    unfold capRest
    refine ContDiffAt.sum fun r _ => ((capLow_analytic t hp r).mul ?_).mul (by fun_prop)
    exact capBasis_coeff (Y := fun z : ℝ × CapVars k => capCenter z.2.1)
      (by intro i; unfold capCenter; fun_prop) (capCenter_inj hi) j r
  · refine ContDiffAt.mul (by fun_prop) (ContDiffAt.sum fun j _ => ?_)
    exact (capWeight_analytic t hi hp j).mul (by unfold capCenter; fun_prop)

theorem capL_analytic (d : ℕ) (t : ℝ) (hi : Function.Injective x.1) (hp : |x.2.2| < 1) :
    AnalyticAt ℝ (fun z : ℝ × CapVars k => capL d k z.1 z.2) (t,x) := by
  apply ContDiffAt.analyticAt
  unfold capL
  refine ContDiffAt.add (ContDiffAt.sum fun m _ => ?_) (by fun_prop)
  have h := capHigh_analytic t hi hp m
  have hr := capPhase_analytic t hp m
  exact contDiffAt_const.mul ((ContDiffAt.mul (by fun_prop) (h.pow 2)).sub
    ((contDiffAt_const.mul hr).mul h))

theorem capG_analytic (d : ℕ) (t : ℝ) (hi : Function.Injective x.1) (hp : |x.2.2| < 1)
    (j : Fin k) : AnalyticAt ℝ (fun z : ℝ × CapVars k => capG d k z.1 z.2 j) (t,x) := by
  apply ContDiffAt.analyticAt
  unfold capG
  have h := capWeight_analytic t hi hp j
  unfold capCenter
  fun_prop

end FlatteningBorderRank.RealExample
end
end
