module

public import FlatteningBorderRank.Algebra.CapCoefficients

/-! # Exact evaluations of the fourth-order coefficient -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Real

theorem capFourth_small :
    capFourthSum 2 = 1/8 ∧ capFourthSum 3 = 2 ∧ capFourthSum 4 = 13/4 := by
  norm_num [capFourthSum, optNodes_two, optNodes_three, optNodes_four, Fin.sum_univ_succ]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  linear_combination (Real.sqrt 5 ^ 2 + 5)/8 * h

theorem capFive : V 5 = 3 * √2 ∧ capFourthSum 5 = 5 := by
  have hn : 2 ≤ (4:ℕ) := by decide
  have he : Even (4:ℕ) := by decide
  constructor
  · rw [V_odd hn he, Real.sqrt_eq_rpow]
    norm_num
  · have hm : chebX 4 2 = 0 := by
      have h := chebX_rev hn 2
      rw [show (2 : Fin 5).rev = 2 by decide] at h
      linarith
    have hf : chebX 4 3 = -chebX 4 1 := chebX_rev hn 1
    have ht : chebX 4 4 = -chebX 4 0 := chebX_rev hn 0
    have hz := chebX_endpoint hn 0 (.inl rfl)
    have hs := chebX_sq hn
    norm_num [Fin.sum_univ_succ, hm,hf,ht,hz] at hs
    have h₁ : chebX 4 1 ^ 2 = 1/2 := by linarith
    have h₄ : (∑ i, chebX 4 i ^ 4) = 5/2 := by
      norm_num [Fin.sum_univ_succ, hm,hf,ht]
      nlinarith [congrArg (fun x : ℝ => x^2) hz, congrArg (fun x : ℝ => x^2) h₁]
    rw [capFourthSum, optNodes_odd hn he]
    simp only [chebNodes, mul_pow, ← mul_sum, h₄, chebScale_pow hn]
    norm_num

theorem capB_examples :
    (↑(Nat.choose 3 3) * V 2 = 1/2 ∧ capB 3 2 = 1/4) ∧
    (↑(Nat.choose 4 4) * V 3 = 2 ∧ capB 4 3 = 7/3) ∧
    (↑(Nat.choose 5 5) * V 4 = 3 ∧ capB 5 4 = 6) ∧
    (↑(Nat.choose 8 6) * V 5 = 84 * √2 ∧ capB 8 5 = 1148/5) ∧
    (↑(Nat.choose 8 3) * V 2 = 28 ∧ capB 8 2 = -168) := by
  obtain ⟨h₂,h₃,h₄⟩ := capFourth_small
  norm_num [capB, capWeightedSquares, capMass, capFixed, capE, h₂, h₃, h₄,
    capFive.1, capFive.2, V_two, V_three, V_four, Nat.choose]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · ring
  · ring_nf
    rw [hs]
    norm_num

end FlatteningBorderRank.RealExample
end
end
