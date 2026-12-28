module

public import FlatteningBorderRank.Algebra.TripleGram

/-! # The cost of restoring the three magnitudes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d : ℕ} {A s : ℝ}

theorem tripleTriangle (Y Z : Arr ℝ (format d)) :
    √(sqF (Y+Z)) ≤ √(sqF Y) + √(sqF Z) := by
  have hc : ∑ a, Y a * Z a ≤ √(sqF Y) * √(sqF Z) := by
    simpa only [sqF,Real.norm_eq_abs,sq_abs] using sum_mul_le_sqrt_mul_sqrt univ Y Z
  have he : sqF (Y+Z) = sqF Y + sqF Z + 2 * ∑ a, Y a * Z a := by
    simp only [sqF,Pi.add_apply,Real.norm_eq_abs,sq_abs,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [he,add_sq,sq_sqrt (sqF_nonneg _),sq_sqrt (sqF_nonneg _)]
  linarith

theorem tripleAtom (a : ℝ) (u : Fin d → Circle) :
    √(sqF (a • capAtom u)) = |a| := by
  have h : capCorr (capAtom u) u = 1 := by
    rw [capCorr_atom]
    exact prod_eq_one (fun _ _ => dir_unit _)
  rw [← sqrt_sq_eq_abs]
  congr 1
  rw [← mul_one (a^2),← h]
  simp only [sqF,capCorr,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,sq_abs,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem tripleWeight_le (w : Fin 3 → ℝ) (u : Fin 3 → Fin d → Circle) :
    √(sqF (weightedSum w u)) ≤ ∑ j, |w j| := by
  rw [show weightedSum w u = w 0 • capAtom (u 0) + w 1 • capAtom (u 1) + w 2 • capAtom (u 2) by
    funext a; simp [weightedSum,capAtom,Fin.sum_univ_succ,add_assoc]]
  refine (tripleTriangle _ _).trans ((add_le_add_left (tripleTriangle _ _) _).trans ?_)
  simp [tripleAtom,Fin.sum_univ_succ,add_assoc]

theorem tripleRestore (hd : 2 ≤ d) (w : Fin 3 → ℝ) (z : Fin 3 → Circle) (hw : ∀ j, |w j| ≤ 1) :
    √(tripleM d) ≤ √(sqF (weightedSum w (fun j (_ : Fin d) => z j))) + (3 - ∑ j, |w j|) := by
  let r := fun j => if 0 ≤ w j then (1:ℝ) else -1
  let u := fun j (_ : Fin d) => z j
  have hr (j) : |r j| = 1 := by unfold r; split <;> norm_num
  have hs (j) : |r j-w j| = 1-|w j| := by
    have h := abs_le.mp (hw j)
    unfold r
    split
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1-w j), abs_of_nonneg (by assumption)]
    · rw [abs_of_nonpos (by linarith : -1-w j ≤ 0),abs_of_nonpos (by linarith : w j ≤ 0)]
      ring
  have he : weightedSum r u = weightedSum w u + weightedSum (fun j => r j-w j) u := by
    funext a
    simp [weightedSum,sub_mul,sum_sub_distrib]
  refine (sqrt_le_sqrt (tripleNorm_signed hd r z hr)).trans ?_
  change √(sqF (weightedSum r u)) ≤ _
  rw [he]
  refine (tripleTriangle _ _).trans (add_le_add le_rfl ((tripleWeight_le _ _).trans ?_))
  simp [hs,sum_sub_distrib]

theorem triplePenalty (hd : 2 ≤ d) (hA : 0 < A) (hs : 0 ≤ s) (hAs : A*s ≤ 1) :
    2*s*√(tripleM d) - s^2 ≤ tripleSymMin d A := by
  obtain ⟨w,z,hw,he⟩ := tripleSymMin_exists (by omega : 0 < d) hA
  let u := fun j (_ : Fin d) => z j
  let x := √(sqF (weightedSum w u))
  have hx : x^2 = sqF (weightedSum w u) := sq_sqrt (sqF_nonneg _)
  have hl : ∑ j, |w j| ≤ 3 := by simpa using sum_le_sum (s := univ) fun j _ => hw j
  have ht : 2*s ≤ 2/A := by rw [le_div_iff₀ hA]; linarith
  have hr := mul_le_mul_of_nonneg_left (tripleRestore hd w z hw) hs
  change s * _ ≤ s * (x + _) at hr
  rw [← he,tripleCost]
  change _ ≤ sqF (weightedSum w u) + 2/A*(3 - ∑ j, w j*(∏ i, (u j i : ℂ)).re)
  linarith only [hr,hx,sq_nonneg (x-s),mul_le_mul ht (sub_le_sub_left (tripleCorr w u) 3)
    (sub_nonneg.mpr hl) (by positivity)]

theorem tripleSymMin_finite (hd : 18 ≤ d) (hA : 0 < A) (hb : A ≤ 13/10) :
    609/1000 < tripleSymMin d A := by
  have h := tripleM_numeric.trans_le (tripleM_mono (by decide : 0 < 18) hd)
  have h₁ : (78048:ℝ)/100000 < √(tripleM d) := by
    rw [lt_sqrt (by norm_num)]
    linarith
  refine lt_of_lt_of_le ?_ (triplePenalty (by omega : 2 ≤ d) hA
    (by norm_num : (0:ℝ) ≤ 10/13) (by linarith))
  linarith

end FlatteningBorderRank.RealExample
