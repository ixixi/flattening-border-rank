module

public import FlatteningBorderRank.Algebra.RealNonattainment
public import FlatteningBorderRank.WExample
public import Mathlib.Data.Nat.Choose.Sum

/-! # Sharp binomial lower bounds for all real rank budgets

A contraction in one direction kills a summand. Its perpendicular costs
no extra terms. The two bounds add according to Pascal's identity.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox

variable {d k : ℕ}

def binTail (d k : ℕ) : ℝ := ↑(∑ j ∈ Finset.Ico k d, (d-1).choose j)

theorem binTail_zero (hd : 0 < d) : binTail d 0 = 2 ^ (d-1) := by
  cases d with
  | zero => omega
  | succ d => simp [binTail, Nat.Ico_zero_eq_range, Nat.sum_range_choose]

theorem binTail_vanish (hk : d ≤ k) : binTail d k = 0 := by
  simp [binTail, Finset.Ico_eq_empty_of_le hk]

theorem binTail_diff (hk : k < d) :
    binTail d k = binTail d (k+1) + ↑((d-1).choose k) := by
  have h : Finset.Ico k d = insert k (Finset.Ico (k+1) d) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  unfold binTail
  rw [h, Finset.sum_insert (by simp), add_comm, Nat.cast_add]

theorem binTail_strict (hk : k < d) : binTail d (k+1) < binTail d k := by
  rw [binTail_diff hk]
  exact lt_add_of_pos_right _ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

theorem binTail_step (hd : 0 < d) (k : ℕ) :
    binTail (d+1) (k+1) = binTail d (k+1) + binTail d k := by
  by_cases hk : k < d
  · cases d with
    | zero => omega
    | succ d =>
      unfold binTail
      simp only [Nat.add_sub_cancel]
      rw [← Finset.sum_Ico_add (fun j => (d+1).choose j) k (d+1) 1]
      simp only [Nat.one_add, Nat.choose_succ_succ, Finset.sum_add_distrib]
      have ht : (∑ j ∈ Finset.Ico k (d+1), d.choose (j+1)) =
          ∑ j ∈ Finset.Ico (k+1) (d+1), d.choose j := by
        rw [← show (∑ j ∈ Finset.Ico (k+1) (d+1+1), d.choose j) =
          ∑ j ∈ Finset.Ico (k+1) (d+1), d.choose j by
            rw [Finset.sum_Ico_succ_top (by omega), Nat.choose_eq_zero_of_lt (by omega), add_zero]]
        simpa only [Nat.add_comm 1] using Finset.sum_Ico_add (fun j => d.choose j) k (d+1) 1
      rw [ht, add_comm, Nat.cast_add]
  · rw [binTail_vanish (by omega), binTail_vanish (by omega),
      binTail_vanish (by omega), add_zero]

theorem rank_contract (hd : 0 < d) (w : Fin 2 → ℝ) {Y : Arr ℝ (format (d+1))}
    (hY : RankLE k Y) : RankLE k (contract w Y) := by
  obtain ⟨s, hs, f, hf⟩ := hY
  suffices RankLE (Fintype.card (Fin s)) (contract w Y) from
    this.mono ((Fintype.card_fin s).trans_le hs)
  apply rank_of_weighted hd (fun j => ∑ i, w i * f j 0 i) (fun j i => f j i.succ)
  intro a
  simp only [contract, hf, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem rank_kill (hd : 0 < d) {Y : Arr ℝ (format (d+1))}
    (hY : RankLE (k+1) Y) : ∃ w, scalar w ≠ 0 ∧ RankLE k (contract w Y) := by
  obtain ⟨s, hs, f, hf⟩ := hY
  cases s with
  | zero =>
    refine ⟨fun _ => 1, by simp [scalar, Complex.ext_iff], 0, Nat.zero_le _, fun i => Fin.elim0 i, ?_⟩
    intro a
    simp [contract, hf]
  | succ s =>
    obtain ⟨w, hw, h0⟩ := annihilator (f 0 0)
    obtain ⟨m, hm, hv⟩ := rank_contract_head hd f hf 0 w h0
    exact ⟨w, hw, m, by omega, hv⟩

theorem perp_normSq (w : Fin 2 → ℝ) :
    Complex.normSq (scalar (perp w)) = Complex.normSq (scalar w) := by
  simp [scalar, Complex.normSq_mk, perp, add_comm]

theorem error_split (w : Fin 2 → ℝ) (c : ℂ) (Y : Arr ℝ (format (d+1))) :
    Complex.normSq (scalar w) * sqF (T (d+1) c - Y) =
      sqF (T d (scalar (perp w) * c) - contract (perp w) Y) +
      sqF (T d (scalar w * c) - contract w Y) := by
  rw [← contract_T, ← contract_T, ← contract_sub, ← contract_sub, add_comm (sqF _) (sqF _),
    contraction_identity, perp_normSq]

theorem lower (hd : 0 < d) (c : ℂ) {Y : Arr ℝ (format d)}
    (hY : RankLE k Y) : Complex.normSq c * binTail d k ≤ sqF (T d c - Y) := by
  induction d generalizing k c with
  | zero => omega
  | succ d ih =>
    cases k with
    | zero =>
      obtain ⟨s, hs, f, hf⟩ := hY
      obtain rfl : s = 0 := by omega
      have h : Y = 0 := by funext a; simp [hf]
      rw [h, sub_zero, sqF_T hd, binTail_zero hd, mul_comm]
    | succ k =>
      by_cases hp : 0 < d
      · obtain ⟨w, hw, hkill⟩ := rank_kill hp hY
        apply (mul_le_mul_iff_right₀ (Complex.normSq_pos.mpr hw)).mp
        rw [error_split, binTail_step hp, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
          ← Complex.normSq_mul]
        have hpw := ih hp (scalar (perp w) * c) (rank_contract hp (perp w) hY)
        rw [Complex.normSq_mul, perp_normSq, ← Complex.normSq_mul] at hpw
        exact add_le_add hpw (ih hp _ hkill)
      rw [binTail_vanish (by omega), mul_zero]
      exact sqF_nonneg _

theorem border_lower (hd : 0 < d) (c : ℂ) {Y : Arr ℝ (format d)}
    (hY : BorderRankLE k Y) : Complex.normSq c * binTail d k ≤ sqF (T d c - Y) := by
  by_contra! h
  let f (Z : Arr ℝ (format d)) := sqF (T d c - Z)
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
  exact (hprop hz).not_ge (lower hd c hZ)

theorem border_exact (hd : 0 < d) {c : ℂ} (hc : c ≠ 0) {Y : Arr ℝ (format d)}
    (hk : k < d) (hk' : 0 < k) (he : sqF (T d c - Y) = Complex.normSq c * binTail d k) :
    ¬ BorderRankLE (k-1) Y := by
  intro h
  have hlt := binTail_strict (show k-1 < d by omega)
  rw [Nat.sub_add_cancel hk'] at hlt
  exact (border_lower hd c h).not_gt (he.trans_lt (mul_lt_mul_of_pos_left hlt
    (Complex.normSq_pos.mpr hc)))

/-- At d = k+1 the strict bound is the rank-d obstruction. Increasing
the order preserves strictness in the contraction that retains budget k. -/
theorem strict_lower (hk : 2 ≤ k) (hkd : k < d) {c : ℂ} (hc : c ≠ 0)
    {Y : Arr ℝ (format d)} (hY : RankLE k Y) :
    Complex.normSq c * binTail d k < sqF (T d c - Y) := by
  induction d generalizing c with
  | zero => omega
  | succ d ih =>
    by_cases he : k = d
    · subst k
      rw [binTail_diff (show d < d+1 by omega), binTail_vanish le_rfl,
        Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, zero_add, mul_one]
      exact strict_separation (by omega) hc hY
    have hp : 0 < d := by omega
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨w, hw, hkill⟩ := rank_kill hp hY
      have hn : scalar (perp w) ≠ 0 :=
        Complex.normSq_pos.mp (by rw [perp_normSq]; exact Complex.normSq_pos.mpr hw)
      apply (mul_lt_mul_iff_right₀ (Complex.normSq_pos.mpr hw)).mp
      rw [error_split, binTail_step hp, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
        ← Complex.normSq_mul]
      have hpw := ih (by omega) (mul_ne_zero hn hc) (rank_contract hp (perp w) hY)
      rw [Complex.normSq_mul, perp_normSq, ← Complex.normSq_mul] at hpw
      exact add_lt_add_of_lt_of_le hpw (lower hp _ hkill)

end FlatteningBorderRank.RealExample
end
end
