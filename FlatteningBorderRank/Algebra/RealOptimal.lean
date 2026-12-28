module

public import FlatteningBorderRank.Algebra.RealTruncation
public import FlatteningBorderRank.Examples
public import SimApprox.Core.Real

/-! # Exact real approximation errors at all budgets -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox

variable {d k : ℕ}

theorem complex_border_iff (hd : 2 ≤ d) {c : ℂ} (hc : c ≠ 0) :
    BorderRankLE (m := format d) k (fun a => (T d c a : ℂ)) ↔ 2 ≤ k := by
  refine ⟨fun h => ?_, fun hk => ((complex_rank (by omega) c).mono hk).border⟩
  by_contra! hk
  have hcuts : AllCuts 1 (T d c) := by
    intro S
    rw [← rank_field_map Complex.ofRealHom]
    exact (h.mono (by omega : k ≤ 1)).allCuts S
  have := (rank_iff (by omega) hc).mp (rank_one_of_allCuts (by omega) hcuts)
  omega

theorem complex_rank_iff (hd : 2 ≤ d) {c : ℂ} (hc : c ≠ 0) :
    RankLE (m := format d) k (fun a => (T d c a : ℂ)) ↔ 2 ≤ k :=
  ⟨fun h => (complex_border_iff hd hc).mp h.border, fun hk => (complex_rank (by omega) c).mono hk⟩

theorem exists_phase (hd : 0 < d) (c : ℂ) (k : ℕ) :
    ∃ u : Fin d → ℂ, (∀ i, ‖u i‖ = 1) ∧ (c * (∏ i, u i) * Complex.I ^ k).re = 0 := by
  by_cases hc : c = 0
  · exact ⟨fun _ => 1, fun _ => norm_one, by simp [hc]⟩
  let w := c * Complex.I ^ k
  have hw : w ≠ 0 := mul_ne_zero hc (pow_ne_zero k Complex.I_ne_zero)
  let z := Complex.I * ↑‖w‖ / w
  have hz : ‖z‖ = 1 := by simp [z, div_self (norm_ne_zero_iff.mpr hw)]
  let j : Fin d := ⟨0, hd⟩
  refine ⟨fun i => if i = j then z else 1, fun i => by by_cases h : i = j <;> simp [h, hz], ?_⟩
  rw [Finset.prod_ite_eq' _ j, ite_eq_left (Finset.mem_univ _), mul_right_comm]
  change (w * (Complex.I * ↑‖w‖ / w)).re = 0
  rw [mul_div_cancel₀ _ hw]
  simp

theorem best_closure (hd : 0 < d) (c : ℂ) (k : ℕ) :
    ∃ Y : Arr ℝ (format d), BorderRankLE k Y ∧
      sqF (T d c - Y) = Complex.normSq c * binTail d k := by
  by_cases hk : 0 < k
  · obtain ⟨u, hu, h⟩ := exists_phase hd c k
    exact ⟨_, border_trunc hd hu c k, by rw [trunc_error hd hu c hk, h]; ring⟩
  obtain rfl : k = 0 := by omega
  refine ⟨0, RankLE.border ⟨0, le_rfl, fun i => Fin.elim0 i, by simp⟩, ?_⟩
  rw [sub_zero, sqF_T hd, binTail_zero hd, mul_comm]

theorem optimal_minimum (hd : 0 < d) (c : ℂ) (k : ℕ) :
    IsLeast {e : ℝ | ∃ Y : Arr ℝ (format d), BorderRankLE k Y ∧ sqF (T d c - Y) = e}
      (Complex.normSq c * binTail d k) := by
  refine ⟨best_closure hd c k, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  exact border_lower hd c hY

theorem sharp (hd : 0 < d) (c : ℂ) {η : ℝ} (hη : Complex.normSq c * binTail d k < η) :
    ∃ Y : Arr ℝ (format d), RankLE k Y ∧ sqF (T d c - Y) < η := by
  obtain ⟨Y, hY, he⟩ := best_closure hd c k
  let f (Z : Arr ℝ (format d)) := sqF (T d c - Z)
  have h : f Y < η := he.trans_lt hη
  have hc : Continuous f := by
    unfold f sqF
    simp only [Pi.sub_apply]
    fun_prop
  obtain ⟨δ,hδ,hprop⟩ := Metric.eventually_nhds_iff.mp ((hc.tendsto Y).eventually_lt_const h)
  obtain ⟨Z,hZ,herr⟩ := hY (δ ^ 2) (pow_pos hδ _)
  have hz : dist Z Y < δ := by
    rw [dist_comm, dist_pi_lt_iff hδ]
    intro a
    rw [dist_eq_norm]
    have hl : ‖Y a - Z a‖ ^ 2 ≤ sqF (Y - Z) :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖(Y - Z) i‖) (Finset.mem_univ a)
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hl.trans_lt herr)
  exact ⟨Z, hZ, hprop hz⟩

theorem optimal_glb (hd : 0 < d) (c : ℂ) (k : ℕ) :
    IsGLB {e : ℝ | ∃ Y : Arr ℝ (format d), RankLE k Y ∧ sqF (T d c - Y) = e}
      (Complex.normSq c * binTail d k) := by
  constructor
  · rintro _ ⟨Y, hY, rfl⟩
    exact lower hd c hY
  · intro b hb
    by_contra! h
    obtain ⟨Y, hY, he⟩ := sharp hd c h
    exact he.not_ge (hb (show sqF (T d c - Y) ∈ _ from ⟨Y, hY, rfl⟩))

theorem optimal_attained_iff (hd : 0 < d) (c : ℂ) (k : ℕ) :
    (∃ Y : Arr ℝ (format d), RankLE k Y ∧ sqF (T d c - Y) = Complex.normSq c * binTail d k) ↔
      k = 0 ∨ k = 1 ∨ d ≤ k ∨ c = 0 := by
  constructor
  · rintro ⟨Y, hY, he⟩
    by_contra! h
    exact (strict_lower (by omega) (by omega) h.2.2.2 hY).ne he.symm
  rintro (rfl | rfl | hk | rfl)
  · refine ⟨0, ⟨0, le_rfl, fun i => Fin.elim0 i, by simp⟩, ?_⟩
    rw [sub_zero, sqF_T hd, binTail_zero hd, mul_comm]
  · obtain ⟨Y, hY, he⟩ := best_closure hd c 1
    exact ⟨Y, rank_one_of_allCuts hd hY.allCuts, he⟩
  · exact ⟨_, (real_rank hd c).mono hk, by simp [binTail_vanish hk, sqF]⟩
  · exact ⟨0, ⟨0, Nat.zero_le _, fun i => Fin.elim0 i, by simp⟩, by simp [T, sqF]⟩

end FlatteningBorderRank.RealExample
end
end
