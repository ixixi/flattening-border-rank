module

public import FlatteningBorderRank.Algebra.GapNodes

/-! # The first three values of the node minimum -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

theorem nodeDen_full {k : ℕ} (y : Fin k → ℝ) (i : Fin k) :
    nodeDen y i = ∏ j, if j = i then 1 else y i - y j := by
  rw [← prod_erase _ (a := i) (by simp)]
  exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm

theorem nodes_two_mem : ![(1:ℝ)/2, -1/2] ∈ nodeSet 2 := by
  refine ⟨?_, by norm_num [Fin.sum_univ_two], ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i
    fin_cases i <;> norm_num [nodeDen_full, Fin.prod_univ_two]

theorem V_two : V 2 = 1/2 := by
  apply le_antisymm
  · have h := V_le (by decide) nodes_two_mem.2.1 nodes_two_mem.2.2
    norm_num [Fin.sum_univ_two] at h
    exact h
  have h := optNodes_den (by decide : 2 ≤ 2) 0
  simp [nodeDen_full, Fin.prod_univ_two] at h
  have hsq := pow_le_pow_left₀ zero_le_one h 2
  rw [sq_abs] at hsq
  rw [V, Fin.sum_univ_two]
  nlinarith [sq_nonneg (optNodes 2 0 + optNodes 2 1)]

theorem optNodes_two : optNodes 2 = ![1/2, -1/2] := by
  symm
  apply optNodes_unique (by decide) nodes_two_mem
  norm_num [V_two, Fin.sum_univ_two]

theorem nodes_three_mem : ![(1:ℝ), 0, -1] ∈ nodeSet 3 := by
  refine ⟨?_, by norm_num [Fin.sum_univ_three], ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i
    fin_cases i <;> norm_num [nodeDen_full, Fin.prod_univ_three]

theorem V_three : V 3 = 2 := by
  apply le_antisymm
  · have h := V_le (by decide) nodes_three_mem.2.1 nodes_three_mem.2.2
    norm_num [Fin.sum_univ_three] at h
    exact h
  have h := optNodes_den (by decide : 2 ≤ 3) 1
  have h₀ : optNodes 3 2 = -optNodes 3 0 := optNodes_symm (by decide) 0
  have h₁ : optNodes 3 1 = 0 := by
    have hh : optNodes 3 1 = -optNodes 3 1 := optNodes_symm (by decide) 1
    linarith
  simp [nodeDen_full, Fin.prod_univ_three, h₀, h₁, ← sq] at h
  rw [V, Fin.sum_univ_three, h₀, h₁]
  nlinarith [sq_abs (optNodes 3 0)]

theorem optNodes_three : optNodes 3 = ![1, 0, -1] := by
  symm
  apply optNodes_unique (by decide) nodes_three_mem
  norm_num [V_three, Fin.sum_univ_three]

theorem nodes_four_mem :
    ![Real.sqrt 5 / 2, (1:ℝ)/2, -1/2, -(Real.sqrt 5 / 2)] ∈ nodeSet 4 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hb : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  refine ⟨?_, by simp [Fin.sum_univ_four]; ring, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at * <;> linarith
  · intro i
    fin_cases i <;> norm_num [nodeDen_full, Fin.prod_univ_four]
    all_goals
      simp only [← abs_mul]
      first
      | apply le_trans _ (le_abs_self _); nlinarith [congrArg (· * Real.sqrt 5) hs]
      | apply le_trans _ (neg_le_abs _); nlinarith [congrArg (· * Real.sqrt 5) hs]

theorem V_four : V 4 = 3 := by
  apply le_antisymm
  · have h := V_le (by decide) nodes_four_mem.2.1 nodes_four_mem.2.2
    norm_num [Fin.sum_univ_four, div_pow, Real.sq_sqrt] at h
    linarith
  let a := optNodes 4 1
  let b := optNodes 4 0
  have h₀ : optNodes 4 3 = -b := optNodes_symm (by decide) 0
  have h₁ : optNodes 4 2 = -a := optNodes_symm (by decide) 1
  have hm := nodeSet_strict (optNodes_mem (by decide : 2 ≤ 4))
  have ha : 0 < a := by
    have ht : optNodes 4 2 < a := hm (by decide : (1 : Fin 4) < 2)
    linarith
  have hab : a < b := hm (by decide : (0 : Fin 4) < 1)
  have h := optNodes_den (by decide : 2 ≤ 4) 1
  norm_num [nodeDen_full, Fin.prod_univ_four, h₀, h₁] at h
  simp only [← abs_mul] at h
  change 1 ≤ |(a - b) * (a + a) * (a + b)| at h
  have hn : (a - b) * (a + a) * (a + b) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
  rw [abs_of_neg hn] at h
  rw [V, Fin.sum_univ_four, h₀, h₁]
  change 3 ≤ b ^ 2 + a ^ 2 + (-a) ^ 2 + (-b) ^ 2
  apply le_of_mul_le_mul_left _ ha
  nlinarith [mul_nonneg (sq_nonneg (2*a-1)) (by linarith : 0 ≤ a+1)]

theorem optNodes_four : optNodes 4 = ![Real.sqrt 5 / 2, 1/2, -1/2, -(Real.sqrt 5 / 2)] := by
  symm
  apply optNodes_unique (by decide) nodes_four_mem
  norm_num [V_four, Fin.sum_univ_four, div_pow, Real.sq_sqrt]

end FlatteningBorderRank.RealExample
