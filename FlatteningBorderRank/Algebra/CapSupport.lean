module

public import FlatteningBorderRank.Algebra.CapReduced

/-! # Supporting inequalities at the limiting nodes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

open CapOpt
variable {k d : ℕ}

theorem capG_base (hk : 2 ≤ k) (d : ℕ) (i : Fin k) :
    (capActive i → capG d k 0 (optNodes k,0) i = 0) ∧
    (¬capActive i → 0 < capG d k 0 (optNodes k,0) i) := by
  rw [capActive_iff hk, capG_zero hk _ (nodeSet_strict (optNodes_mem hk)).injective,
    inv_pow, ← sq_abs]
  refine ⟨fun h => by norm_num [h], fun h => ?_⟩
  have hh := lt_of_le_of_ne (optNodes_den hk i) (Ne.symm h)
  have hp : 1 < |nodeDen (optNodes k) i| ^ 2 := one_lt_pow₀ hh (by decide)
  exact div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)) two_pos

theorem capRows_base (hk : 2 ≤ k) (d : ℕ) :
    capRows d k 0 (optNodes k,0) = 0 := by
  apply (capReduce_zero _).mpr
  exact ⟨fun h => sum_eq_zero fun i _ => (capG_base hk d i).1 (.inl h),
    fun _ i => (capG_base hk d i).1⟩

theorem capStrict_line (hk : 2 ≤ k) (h : Fin k → ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ), StrictAnti (optNodes k + s • h) := by
  have hh (i j : Fin k) :
      ∀ᶠ s in 𝓝 (0:ℝ), i < j → (optNodes k + s • h) j < (optNodes k + s • h) i := by
    by_cases hij : i < j
    · have he : (optNodes k + (0:ℝ) • h) j < (optNodes k + (0:ℝ) • h) i := by
        simpa using nodeSet_strict (optNodes_mem hk) hij
      have hc : ContinuousAt (fun s : ℝ =>
          (optNodes k + s • h) i - (optNodes k + s • h) j) 0 := by fun_prop
      exact (hc.eventually (lt_mem_nhds (sub_pos.mpr he))).mono fun _ hs _ => sub_pos.mp hs
    · exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with s hs
  exact fun i j => hs i j

theorem capG_support (hk : 2 ≤ k) (d : ℕ) {i : Fin k} (hi : capActive i)
    (h : Fin k → ℝ) {s : ℝ} (hs : StrictAnti (optNodes k + s • h)) :
    capG d k 0 (optNodes k + s • h,0) i ≤
      s * ∑ j, (h i - h j) / (optNodes k i - optNodes k j) := by
  have hn := nodeDen_ne_zero hs.injective i
  have hl := Real.log_le_sub_one_of_pos (sq_pos_of_ne_zero (inv_ne_zero hn))
  rw [Real.log_pow, Real.log_inv] at hl
  push_cast at hl
  have hr := node_log_support (nodeSet_strict (optNodes_mem hk)) hs i
  rw [(capActive_iff hk _).mp hi, Real.log_one, sub_zero, Real.log_abs] at hr
  rw [capG_zero hk _ hs.injective]
  apply le_trans _ (hr.trans_eq _)
  · linarith
  · rw [mul_sum]
    exact sum_congr rfl fun j _ => by simp [← mul_div_assoc, mul_sub]

theorem capG_grad_node (hk : 2 ≤ k) (d : ℕ) {i : Fin k} (hi : capActive i)
    (h : Fin k → ℝ) :
    fderiv ℝ (fun x => capG d k 0 x i) (optNodes k,0) (h,0) =
      ∑ j, (h i - h j) / (optNodes k i - optNodes k j) := by
  let g := fun x => capG d k 0 x i
  have ha : AnalyticAt ℝ g (optNodes k,0) :=
    (capG_analytic (x := (optNodes k,0)) d 0 (nodeSet_strict (optNodes_mem hk)).injective
      (by simp) i).curry_right
  let a := ∑ j, (h i - h j) / (optNodes k i - optNodes k j)
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), -g (optNodes k,0) + s * -a + s^2 * 0 ≤
      -g ((optNodes k,0) + s • (h,0)) := by
    filter_upwards [capStrict_line hk h] with s hs
    have hz : ((optNodes k,0) : CapVars k) + s • (h,0) = (optNodes k + s • h,0) := by
      ext <;> simp
    simpa [g, hz, (capG_base hk d i).1 hi, a] using capG_support hk d hi h hs
  have he := (support (f := -g) (u := (h,0)) ha.neg hs).1
  rw [fderiv_neg] at he
  exact neg_injective he

theorem capRows_independent (hk : 2 ≤ k) (d : ℕ) (b : CapRow k → ℝ)
    (hb : ∀ y, (∑ j, b j * fderiv ℝ (fun x => capRows d k 0 x j)
      (optNodes k,0) (y,0)) = 0) : b = 0 := by
  have hz (y : Fin k → ℝ) : (∑ i, nodeSlope (optNodes k) (capLift b) i * y i) = 0 := by
    rw [← nodeSlope_sum, ← hb y, capLift_gradient hk]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : capActive i
    · rw [capG_grad_node hk d hi]
    · rw [capLift_zero _ _ hi, zero_mul, zero_mul]
  have hs : capLift b = 0 := by
    refine capSlope_injective hk (capLift_zero _) (capLift_two _) fun i => ?_
    simpa using hz (fun j => if j = i then 1 else 0)
  exact funext fun j => (capLift_row b j).symm.trans (congrFun hs j.val)

end FlatteningBorderRank.RealExample
end
end
