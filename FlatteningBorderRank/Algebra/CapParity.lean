module

public import FlatteningBorderRank.Algebra.CapGlobal

/-! # Parity and analyticity of the common signed weights -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology CapOpt

variable {k d : ℕ}

namespace CapBranch
variable (B : CapBranch d k)

theorem weights_even : ∀ᶠ t in 𝓝 (0:ℝ),
    capWeight k (-t) (B.X ((-t)^2)) = capWeight k t (B.X (t^2)) := by
  filter_upwards [B.flip] with t hf
  rw [neg_sq, ← capWeight_flip t (B.X (t^2)), hf]

theorem weights_analytic (hk : 2 ≤ k) :
    ∃ b : ℝ → Fin k → ℝ, AnalyticAt ℝ b 0 ∧
      (∀ i, b 0 i = (nodeDen (optNodes k) i)⁻¹) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), b (t^2) = capWeight k t (B.X (t^2)) := by
  let f (t : ℝ) := capWeight k t (B.X (t^2))
  have ha : AnalyticAt ℝ f 0 := by
    apply AnalyticAt.pi (f := fun i t => f t i)
    intro i
    have h := (capWeight_analytic (x := (optNodes k,0)) 0
      (node_injective (optNodes_den hk)) (by simp) i).analyticAt
    rw [← B.base] at h
    have hX : AnalyticAt ℝ (fun t : ℝ => B.X (t^2)) 0 := by
      exact (show AnalyticAt ℝ B.X ((0:ℝ)^2) by simpa using B.analytic).comp (x := 0)
        (f := fun t : ℝ => t^2) (analyticAt_id.fun_pow 2)
    have ha : AnalyticAt ℝ (fun z : ℝ × CapVars k => capWeight k z.1 z.2 i)
        ((0:ℝ), B.X ((0:ℝ)^2)) := by simpa using h
    exact ha.comp (x := 0) (f := fun t : ℝ => (t,B.X (t^2))) (analyticAt_id.prod hX)
  obtain ⟨b,hb,h₀,he⟩ := even_series ha B.weights_even
  refine ⟨b,hb,fun i => ?_,he⟩
  simp [h₀, f, B.base, capWeight_base hk]

theorem reflected (hk : 2 ≤ k) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i : Fin k,
      (B.X (t^2)).1 i.rev = -(B.X (t^2)).1 i ∧
      capWeight k t (B.X (t^2)) i = (-1 : ℝ)^(k-1) * capWeight k t (B.X (t^2)) i.rev ∧
      (Odd (k-1-i.val) → (B.X (t^2)).2.1 i = 0) := by
  filter_upwards [B.flip,B.rev,B.injective hk,B.weights_even] with t hf hr hi hw
  rw [neg_sq] at hw
  intro i
  have hy := congrArg (fun x : CapVars k => x.1 i) hr
  have he := congrArg (fun x : CapVars k => x.2.1 i) hf
  simp only [capRev] at hy
  simp only [capFlip] at he
  refine ⟨neg_eq_iff_eq_neg.mp hy,?_,fun ho => ?_⟩
  · have hb := capWeight_rev t hi i
    rw [hr,hw] at hb
    exact hb
  · rw [ho.neg_one_pow] at he
    linarith

theorem odd_moments (hk : 2 ≤ k) : ∀ᶠ t in 𝓝 (0:ℝ),
    ∀ m : ℕ, Odd (m+(k-1)) →
      ∑ j, capWeight k t (B.X (t^2)) j * (B.X (t^2)).1 j ^ m = 0 := by
  filter_upwards [B.reflected hk] with t ht
  intro m hm
  let f (i : Fin k) := capWeight k t (B.X (t^2)) i * (B.X (t^2)).1 i ^ m
  have he (i : Fin k) : f i.rev = -f i := by
    have hw := (ht i.rev).2.1
    rw [Fin.rev_rev] at hw
    unfold f
    rw [hw,(ht i).1,neg_pow]
    have hs : (-1 : ℝ)^m * (-1 : ℝ)^(k-1) = -1 := by rw [← pow_add, hm.neg_one_pow]
    linear_combination capWeight k t (B.X (t^2)) i * (B.X (t^2)).1 i ^ m * hs
  have h := Equiv.sum_comp Fin.revPerm f
  simp only [Fin.revPerm_apply, he, sum_neg_distrib] at h
  change ∑ j, f j = 0
  linarith

end CapBranch

end FlatteningBorderRank.RealExample
end
end
