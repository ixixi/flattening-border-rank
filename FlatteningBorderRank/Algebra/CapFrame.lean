module

public import FlatteningBorderRank.Algebra.GapSample
public import FlatteningBorderRank.Algebra.GapCenter

/-! # Realizing phases and signed symmetric powers under a finite cap -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {A t : ℝ}

/-- A phase pair on the positive branch can be realized in a constant frame. -/
theorem capFrame (hd : 0 < d) (hk : 0 < k) (hc : c ≠ 0) {p : ℝ} (hp : |p| ≤ 1) :
    ∃ z : Circle, gapPhase c (fun _ : Fin d => z) (k-1) = Real.sqrt (1-p^2) ∧
      gapPhase c (fun _ : Fin d => z) k = p := by
  let r := Real.sqrt (1-p^2)
  let q : ℂ := ⟨r, -p⟩
  have hq : ‖q‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change r * r + -p * -p = _
    rw [← sq, Real.sq_sqrt (by nlinarith [sq_abs p, abs_nonneg p] : 0 ≤ 1 - p^2)]
    ring
  let a := c * Complex.I ^ (k-1)
  have ha : ‖a‖ = ‖c‖ := by simp [a]
  have hn := norm_pos_iff.mpr hc
  let w : Circle := ⟨↑‖c‖ * q / a, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn.le, hq, ha, mul_one,
      div_self hn.ne'])⟩
  obtain ⟨z, hz⟩ := circle_pow_surjective hd w
  change z ^ d = w at hz
  have he : c * (z : ℂ)^d * Complex.I^(k-1) = ↑‖c‖ * q := by
    rw [mul_right_comm, ← Circle.coe_pow, hz]
    exact mul_div_cancel₀ _ (norm_ne_zero_iff.mp (ha.trans_ne hn.ne'))
  refine ⟨z, ?_, ?_⟩
  · simp only [gapPhase, prod_const, card_univ, Fintype.card_fin, he, Complex.re_ofReal_mul]
    exact mul_div_cancel_left₀ _ hn.ne'
  · have he' : c * (z : ℂ)^d * Complex.I^k = ↑‖c‖ * q * Complex.I := by
      rw [← he, mul_assoc _ _ Complex.I, ← pow_succ, Nat.sub_add_cancel hk]
    simp only [gapPhase, prod_const, card_univ, Fintype.card_fin, he', Complex.mul_I_re,
      Complex.im_ofReal_mul, q, mul_neg, neg_neg, mul_div_cancel_left₀ _ hn.ne']

/-- Unit factors in the direction with slope x. -/
theorem capDirection (z : Circle) (x : ℝ) :
    ∃ v : Circle, Real.sqrt (1+x^2) * along z v = 1 ∧
      Real.sqrt (1+x^2) * across z v = x := by
  obtain ⟨v, hv⟩ := sample_direction z x
  have h0 := (hv 0).symm
  have h1 := (hv 1).symm
  simp [frame, dir] at h0 h1
  have he := dir_unit z
  simp [dir] at he
  refine ⟨v, ?_, ?_⟩
  · simp [along, dir]
    linear_combination (z : ℂ).re * h0 + (z : ℂ).im * h1 + he
  · simp [across, dir]
    linear_combination -(z : ℂ).im * h0 + (z : ℂ).re * h1 + x * he

/-- Reconstruct a symmetric decomposition with the prescribed scaled moments. -/
theorem capConstruct (hc : c ≠ 0) (hA : 0 < A) (_ht : 0 < t) (htA : t^(k-1) = A⁻¹)
    (z : Circle) {b x : Fin k → ℝ} (hb : ∀ j, b j ^ 2 * (1 + t^2 * x j ^2)^d ≤ 1) :
    ∃ (w : Fin k → ℝ) (v : Fin k → Circle),
      (∀ j, |w j| = A * ‖c‖ * (|b j| * Real.sqrt (1 + (t*x j)^2) ^ d)) ∧
      (∀ j, |w j| ≤ A * ‖c‖) ∧ ∀ S : Finset (Fin d),
      t^(k-1) * gapCoord c (fun _ => z) (weightedSum w (fun j _ => v j)) S =
        t^S.card * ∑ j, b j * x j ^ S.card := by
  choose v hv hw using fun j => capDirection z (t*x j)
  let r j := Real.sqrt (1 + (t*x j)^2)
  let w j := A * ‖c‖ * (b j * r j ^ d)
  have ha (j) : |w j| = A * ‖c‖ * (|b j| * r j ^ d) := by
    simp only [w, abs_mul, abs_of_pos hA, abs_of_nonneg (norm_nonneg c), abs_pow,
      abs_of_nonneg (show 0 ≤ r j from Real.sqrt_nonneg _)]
  refine ⟨w, v, ha, ?_, ?_⟩
  · intro j
    rw [ha]
    refine mul_le_of_le_one_right (by positivity) ?_
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, sq_abs, ← pow_mul, mul_comm d, pow_mul,
      show r j ^ 2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 1 + (t*x j)^2), mul_pow, one_pow]
    exact hb j
  intro S
  rw [gapCoord_weighted, htA, sum_div, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h (i : Fin d) : r j * (if i ∈ S then across z (v j) else along z (v j)) =
      if i ∈ S then t*x j else 1 := by
    split
    · exact hw j
    · exact hv j
  have hh := prod_congr (s₁ := univ) rfl (fun i _ => h i)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← prod_filter,
    show univ.filter (fun i => i ∈ S) = S by ext; simp, prod_const, mul_pow] at hh
  unfold w
  rw [mul_assoc, mul_assoc, mul_assoc, hh]
  have hn := norm_ne_zero_iff.mpr hc
  field_simp

end FlatteningBorderRank.RealExample
end
end
