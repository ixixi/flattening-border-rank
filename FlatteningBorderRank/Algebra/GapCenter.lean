module

public import FlatteningBorderRank.Algebra.GapWeights

/-! # Centered coordinates for bounded normalized decompositions -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology
open scoped ComplexConjugate

variable {d k : ℕ} {c : ℂ} {A t : ℝ}

/-- Half the argument of the second circular moment provides an exact
centering condition, without choosing signs for the factors. -/
theorem row_frame (v : Fin k → Circle) :
    ∃ u : Circle, (∑ j, along u (v j) * across u (v j)) = 0 ∧
      (∑ j, across u (v j) ^ 2) ≤ ∑ j, along u (v j) ^ 2 := by
  let r := ∑ j, (v j : ℂ) ^ 2
  have he : ∃ u : Circle, r = (‖r‖ : ℂ) * (u : ℂ) ^ 2 := by
    by_cases h : r = 0
    · exact ⟨1, by simp [h]⟩
    let z : Circle := ⟨r / ↑‖r‖, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)])⟩
    refine ⟨lineRoot z, ?_⟩
    rw [← Circle.coe_pow, lineRoot_sq]
    exact (mul_div_cancel₀ r (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))).symm
  obtain ⟨u, hu⟩ := he
  have hz : (∑ j, (conj (u : ℂ) * (v j : ℂ)) ^ 2) = ↑‖r‖ := by
    simp only [mul_pow, ← Finset.mul_sum]
    change _ * r = _
    rw [hu, mul_left_comm, ← mul_pow, Complex.conj_mul', Circle.norm_coe]
    simp
  have h (j) : (conj (u : ℂ) * (v j : ℂ)).re = along u (v j) ∧
      (conj (u : ℂ) * (v j : ℂ)).im = across u (v j) := by
    simp [along, across, dir, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  have hi := congrArg Complex.im hz
  have hr := congrArg Complex.re hz
  simp only [Complex.im_sum, sq, Complex.mul_im, (h _).1, (h _).2,
    Complex.ofReal_im, Finset.sum_add_distrib, mul_comm (across u _)] at hi
  simp only [Complex.re_sum, sq, Complex.mul_re, (h _).1, (h _).2,
    Complex.ofReal_re, Finset.sum_sub_distrib] at hr
  refine ⟨u, by linarith only [hi], ?_⟩
  simp only [sq]
  linarith only [hr, norm_nonneg r]

theorem row_frame_bound (hk : 0 < k) {B : ℝ} (v : Fin k → Circle) (u : Circle)
    (hc : (∑ j, along u (v j) * across u (v j)) = 0)
    (hr : (∑ j, across u (v j) ^ 2) ≤ ∑ j, along u (v j) ^ 2)
    (ha : ∀ j l, across (v j) (v l) ^ 2 ≤ B) (j : Fin k) :
    across u (v j) ^ 2 ≤ 2 * B := by
  let a s := along u (v s)
  let b s := across u (v s)
  have hs : (∑ l, a l ^ 2) + (∑ l, b l ^ 2) = k := by
    rw [← Finset.sum_add_distrib]
    simp [a, b, along_across_sq]
  have hh : (k : ℝ) ≤ 2 * ∑ l, a l ^ 2 := by linarith only [hs, hr]
  have he (l) : across (v j) (v l) = a j * b l - b j * a l := by
    unfold a b along across
    linear_combination -(dir (v j) 0 * dir (v l) 1 - dir (v j) 1 * dir (v l) 0) * dir_unit u
  have hf (l) : across (v j) (v l) ^ 2 =
      (a j * b l)^2 + b j ^ 2 * a l ^ 2 - (2 * a j * b j) * (a l * b l) := by
    rw [he]
    ring
  have hle : (∑ l, across (v j) (v l) ^ 2) ≤ k * B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun l _ => ha j l)
  change (∑ l, a l * b l) = 0 at hc
  simp only [hf, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hc,
    mul_zero, sub_zero] at hle
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr hk)).mp
  have hn : 0 ≤ ∑ l, (a j * b l) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hn, hle, mul_le_mul_of_nonneg_left hh (sq_nonneg (b j))]

/-- Product moments in the rescaled affine coordinates. -/
def mixedMoment (b : Fin k → ℝ) (x : Fin k → Fin d → ℝ) (S : Finset (Fin d)) : ℝ :=
  ∑ j, b j * ∏ i ∈ S, x j i

theorem gapCoord_weighted (c : ℂ) (u : Fin d → Circle) (w : Fin k → ℝ)
    (v : Fin k → Fin d → Circle) (S : Finset (Fin d)) :
    gapCoord c u (weightedSum w v) S = (∑ j, w j * ∏ i,
      (if i ∈ S then across (u i) (v j i) else along (u i) (v j i))) / ‖c‖ := by
  unfold gapCoord rot
  congr 1
  simp only [weightedSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum
    (fun i b => dir (v j i) b * frame (u i) (gapWord S i) b)]
  refine congrArg (w j * ·) (Finset.prod_congr rfl fun i _ => ?_)
  by_cases h : i ∈ S <;> simp [h, gapWord, across, along, Fin.sum_univ_two, frame, dir] <;> ring

/-- The chart gives an exact coordinate formula, center and absolute weights. -/
def GapChart (c : ℂ) (A t : ℝ) (w : Fin k → ℝ) (v : Fin k → Fin d → Circle)
    (u : Fin d → Circle) (b : Fin k → ℝ) (x : Fin k → Fin d → ℝ) : Prop :=
  (∀ S : Finset (Fin d), t ^ (k-1) * gapCoord c u (weightedSum w v) S =
    t ^ S.card * mixedMoment b x S) ∧
  (∀ i, ∑ j, x j i / (1 + (t * x j i) ^ 2) = 0) ∧
  (∀ j, |w j| / (A * ‖c‖) = |b j| * ∏ i, Real.sqrt (1 + (t * x j i) ^ 2))

theorem chart_of_frame (hA : 0 < A) (ht : 0 < t) (htA : t ^ (k-1) = A⁻¹) (hc : c ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (hs : 8 * B * t ^ 2 ≤ 1 / 2)
    (w : Fin k → ℝ) (v : Fin k → Fin d → Circle) (hw : ∀ j, |w j| ≤ A * ‖c‖)
    (u : Fin d → Circle) (hu : ∀ i, ∑ j, along (u i) (v j i) * across (u i) (v j i) = 0)
    (ha : ∀ i j, across (u i) (v j i) ^ 2 ≤ 8 * B * t ^ 2) :
    ∃ (b : Fin k → ℝ) (x : Fin k → Fin d → ℝ), (∀ j, |b j| ≤ 1) ∧
      (∀ j i, |x j i| ≤ Real.sqrt (16 * B)) ∧ GapChart c A t w v u b x := by
  let a j i := along (u i) (v j i)
  let r j i := across (u i) (v j i)
  let x j i := r j i / (t * a j i)
  let b j := w j / (A * ‖c‖) * ∏ i, a j i
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsq (j i) : a j i ^ 2 + r j i ^ 2 = 1 := along_across_sq _ _
  have hl (j i) : 1 / 2 ≤ a j i ^ 2 := by linarith only [hsq j i, ha i j, hs]
  have hnz (j i) : a j i ≠ 0 := by
    intro h
    have h' := hl j i
    norm_num [h] at h'
  have he (j i) : a j i * (t * x j i) = r j i := by
    rw [mul_left_comm, ← mul_assoc]
    exact mul_div_cancel₀ _ (mul_ne_zero ht.ne' (hnz j i))
  have hp (j i) : 1 + (t * x j i)^2 = (a j i ^ 2)⁻¹ := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 (hnz j i)))
    rw [mul_inv_cancel₀ (pow_ne_zero _ (hnz j i)), mul_add, mul_one, ← mul_pow, he, hsq]
  refine ⟨b, x, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [show b j = _ from rfl, abs_mul, abs_div, abs_of_pos (mul_pos hA hn), Finset.abs_prod]
    refine (mul_le_of_le_one_left (by positivity) ((div_le_one (mul_pos hA hn)).mpr (hw j))).trans ?_
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [hsq j i, sq_nonneg (r j i)]
  · intro j i
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, show x j i = _ from rfl, div_pow, div_le_iff₀
      (sq_pos_of_ne_zero (mul_ne_zero ht.ne' (hnz j i))), mul_pow]
    linarith only [ha i j, mul_le_mul_of_nonneg_left (hl j i)
      (show 0 ≤ B * t ^ 2 by positivity)]
  · intro S
    rw [gapCoord_weighted, htA, mixedMoment, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hh (i) :
        (if i ∈ S then across (u i) (v j i) else along (u i) (v j i)) =
          a j i * (if i ∈ S then t * x j i else 1) := by
      split
      · exact (he j i).symm
      · exact (mul_one _).symm
    have hF : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
    simp only [hh, Finset.prod_mul_distrib, ← Finset.prod_filter, hF, Finset.prod_const, b]
    ring
  · intro i
    refine Eq.trans (Finset.sum_congr rfl fun j _ => show x j i / _ =
      (along (u i) (v j i) * across (u i) (v j i)) / t from ?_) ?_
    · rw [hp, div_inv_eq_mul]
      change x j i * a j i ^ 2 = a j i * r j i / t
      rw [eq_div_iff ht.ne', ← he]
      ring
    · rw [← Finset.sum_div, hu, zero_div]
  · intro j
    unfold b
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hA hn), Finset.abs_prod, mul_assoc,
      ← Finset.prod_mul_distrib]
    have hh (i) : |a j i| * Real.sqrt (1 + (t * x j i)^2) = 1 := by
      rw [hp, Real.sqrt_inv, Real.sqrt_sq_eq_abs, mul_inv_cancel₀ (abs_ne_zero.mpr (hnz j i))]
    simp only [hh, Finset.prod_const_one, mul_one]

theorem chart_exists (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hA : 0 < A) (ht : t = gapScale k A) {B : ℝ} (hB : 0 ≤ B)
    (hs : 8 * B * t ^ 2 ≤ 1 / 2) (w : Fin k → ℝ) (v : Fin k → Fin d → Circle)
    (hw : ∀ j, |w j| ≤ A * ‖c‖) (hδ : gapError c k (weightedSum w v) / t ^ 2 ≤ B) :
    ∃ (u : Fin d → Circle) (b : Fin k → ℝ) (x : Fin k → Fin d → ℝ),
      (∀ j, |b j| ≤ 1) ∧ (∀ j i, |x j i| ≤ Real.sqrt (16 * B)) ∧ GapChart c A t w v u b x := by
  have hp : 0 < t := ht.symm ▸ gapScale_pos _ hA
  have hg : (1 : ℝ) ≤ (d-2).choose (k-1) := by
    exact_mod_cast Nat.choose_pos (show k-1 ≤ d-2 by omega)
  have hr (i j l) : across (v j i) (v l i) ^ 2 ≤ 4 * (B * t ^ 2) :=
    (le_mul_of_one_le_right (sq_nonneg _) hg).trans
      (across_sq_le hk hkd hc w v (gapError_upper hc ((div_le_iff₀ (by positivity)).mp hδ)) i j l)
  choose u hu hv using fun i => row_frame (fun j => v j i)
  refine ⟨u, chart_of_frame hA hp (ht.symm ▸ gapScale_pow hk hA) hc hB hs w v hw u hu ?_⟩
  intro i j
  exact (row_frame_bound (by omega) _ _ (hu i) (hv i) (hr i) j).trans_eq (by ring)

end FlatteningBorderRank.RealExample
end
end
