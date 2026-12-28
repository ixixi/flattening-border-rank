module

public import FlatteningBorderRank.Algebra.GapBasic

/-! # Separation of the factors and quantitative bounds on every weight -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology

variable {d k : ℕ}

/-- Coordinates in an oriented orthonormal frame. -/
def along (u v : Circle) : ℝ := dir u 0 * dir v 0 + dir u 1 * dir v 1

def across (u v : Circle) : ℝ := dir u 0 * dir v 1 - dir u 1 * dir v 0

theorem dir_unit (u : Circle) : dir u 0 * dir u 0 + dir u 1 * dir u 1 = 1 := by
  change Complex.normSq (scalar (dir u)) = 1
  rw [dir_scalar, Circle.normSq_coe]

theorem along_across_sq (u v : Circle) : along u v ^ 2 + across u v ^ 2 = 1 := by
  unfold along across
  linear_combination (dir v 0 ^ 2 + dir v 1 ^ 2) * dir_unit u + dir_unit v

theorem across_self (u : Circle) : across u u = 0 := by unfold across; ring

theorem weighted_rank_bound (hd : 0 < d) (w : Fin k → ℝ) (u : Fin k → Fin d → Circle) :
    RankLE k (weightedSum w u) := by
  simpa only [Fintype.card_fin] using rank_of_weighted (X := weightedSum w u)
    hd w (fun j i => dir (u j i)) (fun _ => rfl)

theorem weighted_kill (w : Fin (k+1) → ℝ) (u : Fin (k+1) → Fin (d+1) → Circle)
    (j : Fin (k+1)) :
    contract (perp (dir (u j 0))) (weightedSum w u) =
      weightedSum (fun l => w (j.succAbove l) * across (u j 0) (u (j.succAbove l) 0))
        (fun l i => u (j.succAbove l) i.succ) := by
  funext a
  simp only [contract, weightedSum, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.mul_sum]
  rw [Finset.sum_comm, Fin.sum_univ_succAbove _ j, Fin.sum_univ_two]
  simp only [perp, one_ne_zero, ↓reduceIte]
  rw [show -dir (u j 0) 1 * (w j * (dir (u j 0) 0 * ∏ i, dir (u j i.succ) (a i))) +
    dir (u j 0) 0 * (w j * (dir (u j 0) 1 * ∏ i, dir (u j i.succ) (a i))) = 0 by ring, zero_add]
  exact Finset.sum_congr rfl fun i _ => by simp [across, Fin.sum_univ_two]; ring

theorem weighted_reorder (p : Equiv.Perm (Fin d)) (w : Fin k → ℝ)
    (u : Fin k → Fin d → Circle) :
    reorder p (weightedSum w u) = weightedSum w (fun j i => u j (p i)) := by
  funext a
  simp only [reorder, weightedSum]
  refine Finset.sum_congr rfl fun j _ => congrArg (w j * ·) ?_
  rw [← Equiv.prod_comp p (fun i => dir (u j i) (a (p.symm i)))]
  exact Finset.prod_congr rfl fun i _ => by rw [Equiv.symm_apply_apply]

theorem first_across_sq (hk : k < d) {c : ℂ} (hc : c ≠ 0) {δ : ℝ}
    (w : Fin (k+1) → ℝ) (u : Fin (k+1) → Fin (d+1) → Circle)
    (he : sqF (T (d+1) c - weightedSum w u) ≤
      Complex.normSq c * (binTail (d+1) (k+1) + δ)) (j l : Fin (k+1)) :
    across (u j 0) (u l 0) ^ 2 * ↑((d-1).choose k) ≤ 4 * δ := by
  let E := T (d+1) c - weightedSum w u
  let m := Complex.normSq c * binTail d (k+1)
  let q := excess E m
  have hd : 0 < d := by omega
  have hl (x) : 0 ≤ q x := by
    have hb := lower hd (scalar x * c)
      (rank_contract hd x (weighted_rank_bound (by omega) w u))
    rw [Complex.normSq_mul, mul_assoc, ← contract_T, ← contract_sub] at hb
    exact sub_nonneg.mpr hb
  have hp (s) : Complex.normSq c * ((d-1).choose k : ℝ) ≤ q (perp (dir (u s 0))) := by
    have hr : RankLE k (contract (perp (dir (u s 0))) (weightedSum w u)) := by
      rw [weighted_kill]
      exact weighted_rank_bound hd _ _
    have hb := lower hd (scalar (perp (dir (u s 0))) * c) hr
    rw [Complex.normSq_mul, dir_perp_norm, one_mul, ← contract_T, ← contract_sub,
      binTail_diff hk, mul_add] at hb
    unfold q excess m E
    rw [dir_perp_norm, one_mul]
    linarith only [hb]
  have hq (s) : q (dir (u s 0)) ≤ Complex.normSq c * δ := by
    have ha := contraction_identity (dir (u s 0)) E
    rw [dir_perp_norm, one_mul] at ha
    have hs := hp s
    change sqF E ≤ _ at he
    rw [binTail_step hd, binTail_diff hk] at he
    unfold q excess m at hs ⊢
    rw [dir_perp_norm] at hs
    rw [dir_scalar, Circle.normSq_coe]
    linarith only [he, ha, hs]
  let x := dir (u j 0)
  let y := dir (u l 0)
  let a := along (u j 0) (u l 0)
  let b := across (u j 0) (u l 0)
  have hde : y - a • x = b • perp x := by
    have hn := dir_unit (u j 0)
    funext i
    fin_cases i
    · simp [perp, a, b, along, across, x, y]
      linear_combination -dir (u l 0) 0 * hn
    · simp [perp, a, b, along, across, x, y]
      linear_combination -dir (u l 0) 1 * hn
  have hp' := excess_pair E m y (a • x)
  rw [hde, excess_smul, excess_smul] at hp'
  have hle : a ^ 2 ≤ 1 := by
    linarith only [along_across_sq (u j 0) (u l 0), sq_nonneg b]
  apply (mul_le_mul_iff_right₀ (Complex.normSq_pos.mpr hc)).mp
  linarith only [hp', hl (y + a • x), mul_le_mul_of_nonneg_left (hp j) (sq_nonneg b),
    mul_le_of_le_one_left (hl x) hle, hq j, hq l]

theorem across_sq_le (hk : 2 ≤ k) (hkd : k < d) {c : ℂ} (hc : c ≠ 0) {δ : ℝ}
    (w : Fin k → ℝ) (u : Fin k → Fin d → Circle)
    (he : sqF (T d c - weightedSum w u) ≤ Complex.normSq c * (binTail d k + δ))
    (i : Fin d) (j l : Fin k) :
    across (u j i) (u l i) ^ 2 * ↑((d-2).choose (k-1)) ≤ 4 * δ := by
  cases k with
  | zero => omega
  | succ k =>
    cases d with
    | zero => omega
    | succ d =>
      let p := Equiv.swap 0 i
      rw [← reorder_sqF p, reorder_sub, reorder_T, weighted_reorder] at he
      simpa [p] using first_across_sq (by omega) hc _ _ he j l

theorem first_isolate (hd : 0 < d) {c : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (w : Fin 1 → ℝ) (u : Fin 1 → Fin d → Circle)
    (he : sqF (T d c - weightedSum w u) ≤ Complex.normSq c * (binTail d 1 + δ)) :
    (1 - Real.sqrt δ) * ‖c‖ ≤ |w 0| := by
  let z : Fin d → ℂ := fun i => u 0 i
  have hz (i) : ‖z i‖ = 1 := Circle.norm_coe _
  have hr (a : FullIdx (format d)) :
      rot z (weightedSum w u) a = if a = 0 then w 0 else 0 := by
    have hf (i b) : dir (u 0 i) b = frame (z i) 0 b := by simp [dir, frame, z]
    simp only [rot, weightedSum, Fin.sum_univ_one, hf, mul_assoc, ← Finset.mul_sum,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => frame (z i) 0 b * frame (z i) (a i) b)]
    simp [frame_orth (hz _), Finset.prod_boole, funext_iff, eq_comm]
  let X := rot z (T d c)
  have hX : |X 0| ≤ ‖c‖ := by
    unfold X
    rw [rot_T]
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    simp [norm_prod, hz]
  have h1 : X 0 * w 0 ≤ ‖c‖ * |w 0| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hX (abs_nonneg _)
  have heq : sqF (T d c - weightedSum w u) =
      sqF (T d c) + (w 0 ^ 2 - 2 * X 0 * w 0) := by
    rw [← rot_sqF hz, rot_sub, ← rot_sqF hz (T d c)]
    change sqF (X - _) = sqF X + _
    have h (a : FullIdx (format d)) :
        ‖(X - rot z (weightedSum w u)) a‖ ^ 2 = ‖X a‖ ^ 2 +
          (if a = 0 then w 0 ^ 2 - 2 * X 0 * w 0 else 0) := by
      rw [Pi.sub_apply, hr, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      split
      · subst a
        ring
      · ring
    simp only [sqF, h, Finset.sum_add_distrib]
    simp
  have hb := binTail_diff (show 0 < d by omega)
  rw [binTail_zero hd, Nat.choose_zero_right, Nat.cast_one] at hb
  rw [heq, sqF_T hd, hb, Complex.normSq_eq_norm_sq] at he
  have h : ‖c‖ - |w 0| ≤ Real.sqrt δ * ‖c‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hδ]
    linarith only [he, h1, sq_abs (w 0)]
  linarith only [h]

theorem isolate_bound (hkd : k+1 < d) {c : ℂ} {δ q : ℝ} (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (w : Fin (k+1) → ℝ) (u : Fin (k+1) → Fin d → Circle)
    (he : sqF (T d c - weightedSum w u) ≤ Complex.normSq c * (binTail d (k+1) + δ))
    (ha : ∀ i j l, |across (u j i) (u l i)| ≤ q) (j : Fin (k+1)) :
    (1 - Real.sqrt δ) * ‖c‖ ≤ |w j| * q ^ k := by
  induction k generalizing d c with
  | zero =>
    simpa only [Fin.eq_zero j, pow_zero, mul_one] using first_isolate (by omega) hδ w u he
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      have hd : 0 < d := by omega
      obtain ⟨s, hs⟩ := exists_ne j
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hs.symm
      let x := dir (u s 0)
      have hx : Complex.normSq (scalar x) = 1 := by rw [dir_scalar, Circle.normSq_coe]
      have hb := lower hd (scalar x * c)
        (rank_contract hd x (weighted_rank_bound (by omega) w u))
      rw [Complex.normSq_mul, hx, one_mul] at hb
      have he' := error_split x c (weightedSum w u)
      rw [hx, one_mul] at he'
      rw [binTail_step hd] at he
      have hl : sqF (T d (scalar (perp x) * c) - contract (perp x) (weightedSum w u)) ≤
          Complex.normSq (scalar (perp x) * c) * (binTail d (k+1) + δ) := by
        rw [Complex.normSq_mul, perp_normSq, hx, one_mul]
        linarith only [hb, he, he']
      unfold x at hl
      rw [weighted_kill] at hl
      have hh := ih (by omega) _ _ hl (fun i j l => ha i.succ _ _) l
      have hu : ‖scalar (perp x)‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, perp_normSq,
          hx, Real.sqrt_one]
      rw [norm_mul, hu, one_mul, abs_mul] at hh
      refine hh.trans ?_
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha 0 _ _) (abs_nonneg _)) (pow_nonneg hq _)

theorem weight_isolated (hk : 2 ≤ k) (hkd : k < d) {c : ℂ} (hc : c ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (w : Fin k → ℝ) (u : Fin k → Fin d → Circle)
    (he : sqF (T d c - weightedSum w u) ≤ Complex.normSq c * (binTail d k + δ))
    (j : Fin k) :
    (1 - Real.sqrt δ) * ‖c‖ ≤ |w j| * Real.sqrt (4 * δ / ↑((d-2).choose (k-1))) ^ (k-1) := by
  let g : ℝ := (d-2).choose (k-1)
  have hg : 0 < g := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have ha (i s l) : |across (u s i) (u l i)| ≤ Real.sqrt (4 * δ / g) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (le_div_iff₀ hg).mpr (across_sq_le hk hkd hc _ _ he i s l)
  cases k with
  | zero => omega
  | succ k => exact isolate_bound hkd hδ (Real.sqrt_nonneg _) _ _ he ha j

theorem gapError_upper {c : ℂ} (hc : c ≠ 0) {δ : ℝ} {Y : Arr ℝ (format d)}
    (he : gapError c k Y ≤ δ) :
    sqF (T d c - Y) ≤ Complex.normSq c * (binTail d k + δ) := by
  rw [gapError, sub_le_iff_le_add, div_le_iff₀ (Complex.normSq_pos.mpr hc),
    add_comm, mul_comm] at he
  exact he

theorem weighted_gapError_pos (hk : 2 ≤ k) (hkd : k < d) {c : ℂ} (hc : c ≠ 0)
    (w : Fin k → ℝ) (u : Fin k → Fin d → Circle) :
    0 < gapError c k (weightedSum w u) := by
  rw [gapError, sub_pos, lt_div_iff₀ (Complex.normSq_pos.mpr hc), mul_comm]
  exact strict_lower hk hkd hc (weighted_rank_bound (by omega) _ _)

/-- The bound holds for every summand and needs no cap. It is informative for
excess below one. -/
theorem individual_weight_lower (hk : 2 ≤ k) (hkd : k < d) {c : ℂ} (hc : c ≠ 0)
    (w : Fin k → ℝ) (u : Fin k → Fin d → Circle) (j : Fin k) :
    let δ := gapError c k (weightedSum w u)
    (1 - Real.sqrt δ) * (↑((d-2).choose (k-1)) / (4 * δ)) ^ ((↑(k-1) : ℝ) / 2)
      ≤ |w j| / ‖c‖ := by
  intro δ
  let g : ℝ := (d-2).choose (k-1)
  have hg : 0 < g := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hδ : 0 < δ := weighted_gapError_pos hk hkd hc _ _
  have h := weight_isolated hk hkd hc hδ.le w u (gapError_upper hc le_rfl) j
  have hp : 0 < Real.sqrt (4 * δ / g) := by positivity
  have hr : (g / (4 * δ)) ^ ((↑(k-1) : ℝ) / 2) =
      (Real.sqrt (4 * δ / g) ^ (k-1))⁻¹ := by
    rw [show g / (4 * δ) = (4 * δ / g)⁻¹ by rw [inv_div],
      Real.inv_rpow (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 2
    ring
  rw [hr, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hp _), div_mul_eq_mul_div,
    le_div_iff₀ (norm_pos_iff.mpr hc)]
  exact h

/-- Even the smallest weight must escape on any minimizing sequence. -/
theorem all_weights_escape (hk : 2 ≤ k) (hkd : k < d) {c : ℂ} (hc : c ≠ 0)
    (w : ℕ → Fin k → ℝ) (u : ℕ → Fin k → Fin d → Circle)
    (ht : Tendsto (fun n => sqF (T d c - weightedSum (w n) (u n))) atTop
      (𝓝 (Complex.normSq c * binTail d k))) (B : ℝ) :
    ∀ᶠ n in atTop, ∀ j, B < |w n j| := by
  let δ n := gapError c k (weightedSum (w n) (u n))
  let g : ℝ := (d-2).choose (k-1)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, gapError, mul_div_cancel_left₀ _ (Complex.normSq_pos.mpr hc).ne', sub_self] using
      (ht.div_const (Complex.normSq c)).sub_const (binTail d k)
  have hl := ((tendsto_const_nhds (x := 1)).sub hδ.sqrt).mul_const ‖c‖
  have hr := ((((hδ.const_mul 4).div_const g).sqrt.pow (k-1)).const_mul B)
  simp only [Real.sqrt_zero, sub_zero, one_mul] at hl
  simp only [mul_zero, zero_div, Real.sqrt_zero, zero_pow (show k-1 ≠ 0 by omega)] at hr
  filter_upwards [hr.eventually_lt hl (norm_pos_iff.mpr hc)] with n hn j
  by_contra! h
  refine hn.not_ge ((weight_isolated hk hkd hc (weighted_gapError_pos hk hkd hc _ _).le
    (w n) (u n) (gapError_upper hc le_rfl) j).trans ?_)
  exact mul_le_mul_of_nonneg_right h (by positivity)

end FlatteningBorderRank.RealExample
end
end
