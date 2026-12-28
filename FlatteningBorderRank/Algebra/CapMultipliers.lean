module

public import FlatteningBorderRank.Algebra.GapEven

/-! # Strict multipliers and independence at the optimal nodes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial Real

variable {k n : ℕ}

/-- For two nodes the two constraints have the same node differential.
The implicit equations use the sum of the two half-scaled constraints. -/
def capActive {k : ℕ} (i : Fin k) : Prop := k = 2 ∨ (0 < i.val ∧ i.val + 1 < k)

instance capActiveDecidable (i : Fin k) : Decidable (capActive i) := by
  unfold capActive
  infer_instance

theorem capActive_succ (hn : 2 ≤ n) (i : Fin (n+1)) :
    capActive i ↔ ¬(i = 0 ∨ i = Fin.last n) := by
  simp only [capActive, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  omega

theorem capActive_rev (i : Fin k) : capActive i.rev ↔ capActive i := by
  simp only [capActive, Fin.val_rev]
  omega

theorem capActive_iff (hk : 2 ≤ k) (i : Fin k) :
    capActive i ↔ |nodeDen (optNodes k) i| = 1 := by
  rcases hk.eq_or_lt with rfl | hk
  · fin_cases i <;> norm_num [capActive, optNodes_two, nodeDen_full, Fin.prod_univ_two]
  obtain _ | n := k
  · omega
  have hn : 2 ≤ n := by omega
  rw [capActive_succ hn, ← inv_eq_one]
  rcases Nat.even_or_odd n with h | ⟨m, rfl⟩
  · rw [optNodes_weight_odd hn h]
    split <;> norm_num [*]
  · have hm : 1 ≤ m := by omega
    rw [optNodes_weight_even hm]
    have ha : jacA m ≠ 1 := by linarith [(jacA_mem hm).2]
    split <;> simp [*]

theorem chebMu_pos (hn : 2 < n) {i : Fin (n+1)}
    (hi : ¬(i = 0 ∨ i = Fin.last n)) : 0 < chebMu n i := by
  have h0 : 0 < i.val := Nat.pos_of_ne_zero fun he => hi (.inl (Fin.ext he))
  have h1 : i.val < n := Fin.lt_last_iff_ne_last.mpr (fun he => hi (.inr he))
  have hn' : (2:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hπ := Real.pi_pos
  have h₀ : (1:ℝ) ≤ i.val := by exact_mod_cast h0
  have h₁ : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast h1
  have hA : π / n ≤ i.val * π / n :=
    div_le_div_of_nonneg_right (by nlinarith) hn0.le
  have hB : π / n ≤ π - i.val * π / n := by
    field_simp
    nlinarith
  have aux (x : ℝ) (hl : π/n ≤ x) (hr : x ≤ π/2) : 2/(n:ℝ) < sin x := by
    rw [show 2 / (n:ℝ) = 2 / π * (π/n) by field_simp]
    apply lt_of_lt_of_le (Real.mul_lt_sin (by positivity) ?_)
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [show 0 < π / n by positivity]) hr hl)
    field_simp
    nlinarith
  have hs : 2 / (n:ℝ) < sin (i.val * π / n) := by
    rcases le_total (i.val * π / n) (π / 2) with h | h
    · exact aux _ hA h
    · rw [← sin_pi_sub]
      exact aux _ hB (by linarith)
  have h := pow_lt_pow_left₀ hs (by positivity) (show 2 ≠ (0:ℕ) by decide)
  rw [Real.sin_sq, div_pow] at h
  rw [chebMu, chebX, Chebyshev.node]
  rcases neg_one_pow_eq_or ℝ i.val with he | he
  · rw [he, sub_self, mul_zero, sub_zero]
    exact lt_of_le_of_lt (by positivity) h
  · rw [he]
    convert sub_pos.mpr h using 1
    ring

/-- The only possible linear relation among the logarithmic gradients is
a multiple of the reciprocal nodal derivatives. -/
theorem nodeSlope_kernel (hk : 0 < k) {x μ : Fin k → ℝ} (hx : Function.Injective x)
    (h : ∀ i, nodeSlope x μ i = 0) :
    ∃ c : ℝ, ∀ i, μ i * nodeDen x i = c := by
  let r := fun i => μ i * nodeDen x i
  let B := Lagrange.interpolate univ x r
  have hd : B.natDegree < k := by
    by_cases hB : B = 0
    · simpa [hB]
    rw [natDegree_lt_iff_degree_lt hB]
    simpa only [card_univ, Fintype.card_fin] using Lagrange.degree_interpolate_lt r (s := univ) hx.injOn
  have he (i : Fin k) : B.eval (x i) = μ i * nodeDen x i :=
    Lagrange.eval_interpolate_at_node r hx.injOn (mem_univ i)
  have hd' : derivative B = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · intro i
      rw [nodeSlope_poly hx hd he, h, mul_zero]
    · rw [Fintype.card_fin]
      exact (natDegree_derivative_le B).trans_lt (lt_of_le_of_lt (Nat.sub_le _ _) hd)
  exact ⟨B.coeff 0, fun i => by rw [← he i, eq_C_of_derivative_eq_zero hd', eval_C]; simp⟩

theorem capSlope_injective (hk : 2 ≤ k) {μ : Fin k → ℝ}
    (hμ : ∀ i, ¬ capActive i → μ i = 0)
    (h₂ : k = 2 → ∀ i j, μ i = μ j)
    (h : ∀ i, nodeSlope (optNodes k) μ i = 0) : μ = 0 := by
  have hin := (nodeSet_strict (optNodes_mem hk)).injective
  obtain ⟨c, hc⟩ := nodeSlope_kernel (by omega) hin h
  have hz : c = 0 := by
    rcases hk.eq_or_lt with rfl | hk
    · have hh₀ := hc 0
      have hh₁ := hc 1
      norm_num [optNodes_two, nodeDen_full, Fin.prod_univ_two] at hh₀ hh₁
      linarith [h₂ rfl 0 1]
    · let i : Fin k := ⟨0, by omega⟩
      rw [← hc i, hμ i (by simp [i, capActive]; omega), zero_mul]
  exact funext fun i => (mul_eq_zero.mp ((hc i).trans hz)).resolve_right (nodeDen_ne_zero hin i)


theorem capSlope_certificate (hk : 2 ≤ k) :
    ∃ (μ : Fin k → ℝ) (c : ℝ), 0 < c ∧
      (∀ i, if capActive i then 0 < μ i else μ i = 0) ∧
      (k = 2 → ∀ i j, μ i = μ j) ∧
      ∀ i, nodeSlope (optNodes k) μ i = c * optNodes k i := by
  rcases hk.eq_or_lt with rfl | hk
  · refine ⟨fun _ => 1, 4, by norm_num, by simp [capActive], by simp, ?_⟩
    intro i
    fin_cases i <;> norm_num [optNodes_two, nodeSlope, Fin.sum_univ_two]
  rcases (show 3 ≤ k by omega).eq_or_lt with rfl | hk'
  · refine ⟨![0,1,0], 1, one_pos, ?_, by omega, ?_⟩
    · intro i
      fin_cases i <;> norm_num [capActive]
    · intro i
      fin_cases i <;> norm_num [optNodes_three, nodeSlope, Fin.sum_univ_three]
  obtain _ | n := k
  · omega
  have hn : 2 ≤ n := by omega
  rcases Nat.even_or_odd n with he | ⟨m, rfl⟩
  · have hc : (0:ℝ) < (n:ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
    have ha := chebScale_pos hn
    refine ⟨chebMu n, _, div_pos hc (sq_pos_of_pos ha), ?_, by omega, ?_⟩
    · intro i
      simp only [capActive_succ hn]
      split
      · exact chebMu_pos (by omega) ‹_›
      · exact chebMu_endpoint hn he i (not_not.mp ‹_›)
    · rw [optNodes_odd hn he]
      exact nodeSlope_scale _ ha (chebX_slope hn he)
  · have hm : 1 ≤ m := by omega
    obtain ⟨x, hx, h0, hn', hz, hs⟩ := jacH_alternation hm
    have hh := monic_eq_nodal hx.injective (jacH_monic _ _) (jacH_natDegree _ _) hz
    have hc := nodal_center_of_even hx (jacH_monic _ _) (jacH_natDegree _ _) hz
      (fun t => by simp [jacH, jacF_even])
    obtain ⟨ha, ha'⟩ := jacA_mem hm
    have hb := jacScale_pos ha (jacF_pos hm)
    have hd := jacNodes_abs_den ha (jacF_pos hm) (jacF_even _ _ _) hx h0 hn' hh
    have hI : (jacI m (jacA m)).eval (x 0) = 0 := by rw [h0, jacI_one]
    have hJ : (jacI m (jacA m)).eval (x (Fin.last (2*m+1))) = 0 := by
      rw [hn', jacI_neg_one hm]
    have ho := balance_optimal (by omega) hb hx hc hh (jacI_deriv m (jacA m)) hI hJ hs
      (fun i => by rw [hd]; split; exact (one_le_inv₀ ha).mpr (by linarith); exact le_rfl)
      (fun i hi => by rw [hd, ite_eq_right hi])
    refine ⟨balanceMu x (jacI m (jacA m)), _, div_pos one_pos (sq_pos_of_pos hb),
      ?_, by omega, ?_⟩
    · intro i
      simp only [capActive_succ hn]
      split
      · exact balanceMu_pos hx (hs i ‹_›)
      · rcases not_not.mp ‹_› with rfl | rfl <;> simp [balanceMu, hI, hJ]
    · rw [← ho]
      exact nodeSlope_scale _ hb (balanceMu_slope hx hc hh (jacI_deriv m (jacA m)))

theorem capMultipliers (hk : 2 ≤ k) {M : ℝ} (hM : 0 < M) :
    ∃ η : Fin k → ℝ, (∀ i, if capActive i then 0 < η i else η i = 0) ∧
      (k = 2 → ∀ i j, η i = η j) ∧
      ∀ i, nodeSlope (optNodes k) η i = 2 * M * optNodes k i := by
  obtain ⟨μ, c, hc, ha, h₂, hs⟩ := capSlope_certificate hk
  let r := 2 * M / c
  have hr : 0 < r := by unfold r; positivity
  refine ⟨fun i => r * μ i, ?_, fun h i j => congrArg (r * ·) (h₂ h i j), ?_⟩
  · intro i
    specialize ha i
    by_cases h : capActive i <;> simp only [h, ite_true, ite_false] at ha ⊢
    · exact mul_pos hr ha
    · rw [ha, mul_zero]
  · intro i
    trans r * nodeSlope (optNodes k) μ i
    · simp only [nodeSlope, mul_sum, ← mul_add, mul_div_assoc]
    · rw [hs, ← mul_assoc, show r * c = 2 * M from div_mul_cancel₀ _ hc.ne']

end FlatteningBorderRank.RealExample
end
end
