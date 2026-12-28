module

public import FlatteningBorderRank.Algebra.CapSmall

/-! # Three terms in units of the coefficient cap -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d : ℕ} {A : ℝ}

def tripleCost (A : ℝ) (w : Fin 3 → ℝ) (u : Fin 3 → Fin d → Circle) : ℝ :=
  sqF (weightedSum w u) + 2/A*(3 - ∑ j, w j * (∏ i, (u j i : ℂ)).re)

def tripleMin (d : ℕ) (A : ℝ) : ℝ :=
  (gap d 3 1 A + binTail d 3 - 2^(d-1) + 6*A)/A^2

def tripleSymMin (d : ℕ) (A : ℝ) : ℝ :=
  (symGap d 3 1 A + binTail d 3 - 2^(d-1) + 6*A)/A^2

theorem tripleCorr (w : Fin 3 → ℝ) (u : Fin 3 → Fin d → Circle) :
    ∑ j, w j * (∏ i, (u j i : ℂ)).re ≤ ∑ j, |w j| :=
  sum_le_sum fun j _ => by
    let z := ∏ i, (u j i : ℂ)
    have h : ‖z‖ = 1 := by simp [z, norm_prod]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm z).trans_eq h)

theorem tripleCost_norm (hA : 0 < A) (w : Fin 3 → ℝ) (u : Fin 3 → Fin d → Circle)
    (hw : ∀ j, |w j| ≤ 1) : sqF (weightedSum w u) ≤ tripleCost A w u := by
  have h := (tripleCorr w u).trans (sum_le_sum (s := univ) (fun j _ => hw j))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h))

theorem tripleNorm (w : Fin 3 → ℝ) (u : Fin 3 → Fin d → Circle) :
    sqF (weightedSum w u) = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 +
      2*(w 0*w 1*(∏ i, along (u 0 i) (u 1 i)) +
         w 0*w 2*(∏ i, along (u 0 i) (u 2 i)) +
         w 1*w 2*(∏ i, along (u 1 i) (u 2 i))) := by
  rw [show weightedSum w u =
      0 - (-w 0) • capAtom (u 0) - (-w 1) • capAtom (u 1) - (-w 2) • capAtom (u 2) by
        funext a; simp [weightedSum, Fin.sum_univ_succ, capAtom, add_assoc],
    capAtom_error, capAtom_error, capAtom_error, capCorr_sub, capCorr_sub, capCorr_sub,
    capCorr_atom, capCorr_atom, capCorr_atom]
  simp [sqF, capCorr]
  ring

theorem tripleCost_gap (hd : 0 < d) (hA : 0 < A) (w : Fin 3 → ℝ) (u : Fin 3 → Fin d → Circle) :
    (gapError 1 3 (weightedSum (fun j => A*w j) u) + binTail d 3 - 2^(d-1) + 6*A)/A^2 =
      tripleCost A w u := by
  have he : ∑ a, T d 1 a * weightedSum w u a = ∑ j, w j * (∏ i, (u j i : ℂ)).re := by
    simp only [weightedSum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← one_mul (∏ i, (u j i : ℂ)), ← capCorr_target]
    simp only [capCorr, capAtom, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h : sqF (T d 1 - weightedSum (fun j => A*w j) u) = sqF (T d 1) +
      A^2 * sqF (weightedSum w u) - 2*A*(∑ a, T d 1 a * weightedSum w u a) := by
    have ha : weightedSum (fun j => A*w j) u = A • weightedSum w u := by
      funext a; simp [weightedSum, mul_sum, mul_assoc]
    rw [ha]
    simp only [sqF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [gapError, h, he, sqF_T hd, map_one, mul_one, div_one, tripleCost]
  field_simp
  ring

theorem tripleMin_le (hd : 0 < d) (hA : 0 < A) (w : Fin 3 → ℝ) (u : Fin 3 → Fin d → Circle)
    (hw : ∀ j, |w j| ≤ 1) : tripleMin d A ≤ tripleCost A w u := by
  rw [tripleMin, ← tripleCost_gap hd hA]
  gcongr
  exact (gap_min d 3 1 hA.le).2 ⟨_, u, fun j => by
    simpa [abs_mul, abs_of_pos hA] using mul_le_mul_of_nonneg_left (hw j) hA.le,rfl⟩

theorem tripleSymMin_le (hd : 0 < d) (hA : 0 < A) (w : Fin 3 → ℝ) (z : Fin 3 → Circle)
    (hw : ∀ j, |w j| ≤ 1) :
    tripleSymMin d A ≤ tripleCost A w (fun j (_ : Fin d) => z j) := by
  rw [tripleSymMin, ← tripleCost_gap hd hA]
  gcongr
  exact (symGap_min d 3 1 hA.le).2 ⟨_, z, fun j => by
    simpa [abs_mul, abs_of_pos hA] using mul_le_mul_of_nonneg_left (hw j) hA.le,rfl⟩

theorem tripleMin_exists (hd : 0 < d) (hA : 0 < A) :
    ∃ (w : Fin 3 → ℝ) (u : Fin 3 → Fin d → Circle), (∀ j, |w j| ≤ 1) ∧
      tripleCost A w u = tripleMin d A := by
  obtain ⟨w,u,hw,he⟩ := (gap_min d 3 1 hA.le).1
  refine ⟨fun j => w j/A, u, fun j => ?_, ?_⟩
  · rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
    simpa using hw j
  · simp only [← tripleCost_gap hd hA, mul_div_cancel₀ _ hA.ne', he, tripleMin]

theorem tripleSymMin_exists (hd : 0 < d) (hA : 0 < A) :
    ∃ (w : Fin 3 → ℝ) (z : Fin 3 → Circle), (∀ j, |w j| ≤ 1) ∧
      tripleCost A w (fun j (_ : Fin d) => z j) = tripleSymMin d A := by
  obtain ⟨w,z,hw,he⟩ := (symGap_min d 3 1 hA.le).1
  refine ⟨fun j => w j/A, z, fun j => ?_, ?_⟩
  · rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
    simpa using hw j
  · simp only [← tripleCost_gap hd hA, mul_div_cancel₀ _ hA.ne', he, tripleSymMin]

end FlatteningBorderRank.RealExample
