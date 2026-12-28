module

public import FlatteningBorderRank.Algebra.BinaryForm

/-! # Distance to binary forms with a multiple real projective root

We work in the orthonormal frame (z, iz). In the chart t ↦ tz + iz
the distinguished projective root is at t = 0. A univariate divisibility
test gives both the homogeneous factorization and the coordinate support.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Polynomial

variable {d k r : ℕ} {c : ℂ} {Y : Arr ℝ (format d)}

def binaryChart (Y : Arr ℝ (format d)) (z : Circle) : ℝ[X] :=
  ∑ j ∈ range (d+1), C (binaryCoeff (rot (fun _ => z) Y) j) * X ^ (d-j)

/-- The cone, including the zero form, with a real projective root
of multiplicity at least r. -/
def rootLocus (r : ℕ) (Y : Arr ℝ (format d)) : Prop :=
  Symmetric Y ∧ ∃ z : Circle, X^r ∣ binaryChart Y z

theorem binaryChart_eval (Y : Arr ℝ (format d)) (z : Circle) (t : ℝ) :
    (binaryChart Y z).eval t = binaryEval Y (framePoint z t 1) := by
  rw [binaryEval_frame, binaryEval_expand]
  simp [binaryChart, eval_finsetSum]

theorem binaryChart_coeff (Y : Arr ℝ (format d)) (z : Circle) {n : ℕ} (hn : n ≤ d) :
    (binaryChart Y z).coeff n = binaryCoeff (rot (fun _ => z) Y) (d-n) := by
  rw [binaryChart, finsetSum_coeff, sum_eq_single_of_mem (d-n) (mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow, ite_eq_left (by omega)]
  intro j hj hne
  have := mem_range.mp hj
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- The homogeneous cofactor has degree d−r. -/
theorem binaryChart_factor (hr : r ≤ d) (Y : Arr ℝ (format d)) (z : Circle) :
    X^r ∣ binaryChart Y z ↔ ∃ g : ℕ → ℝ, ∀ x y : ℝ,
      binaryEval Y (framePoint z x y) =
        x^r * ∑ j ∈ range (d-r+1), g j * x^(d-r-j) * y^j := by
  constructor
  · intro h
    let q := binaryCoeff (rot (fun _ => z) Y)
    refine ⟨q, fun x y => ?_⟩
    rw [binaryEval_frame, binaryEval_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← sum_subset (range_mono (show d-r+1 ≤ d+1 by omega))
      (s₂ := range (d+1)) (by
        intro j hj hj'
        simp only [mem_range] at hj hj'
        have h0 := X_pow_dvd_iff.mp h (d-j) (by omega)
        rw [binaryChart_coeff _ _ (by omega), show d-(d-j) = j by omega] at h0
        rw [h0, zero_mul, zero_mul])]
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show d-j = r+(d-r-j) by omega, pow_add]
    unfold q
    ring
  rintro ⟨g, hg⟩
  refine ⟨∑ j ∈ range (d-r+1), C (g j) * X^(d-r-j), Polynomial.funext fun t => ?_⟩
  rw [binaryChart_eval, hg]
  simp [eval_finsetSum]

/-- A multiplicity bound becomes a support bound in the rotated frame. -/
theorem binaryChart_support (hk : 0 < k) (hkd : k ≤ d) (hY : Symmetric Y) (z : Circle) :
    X^(d-k+1) ∣ binaryChart Y z ↔
      ∀ a, k ≤ weight a → rot (fun _ => z) Y a = 0 := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h a ha
    have hw := weight_le a
    have hz := h (d-weight a) (by omega)
    rw [binaryChart_coeff _ _ (by omega), show d-(d-weight a) = weight a by omega,
      (hY.rotate z).coeff] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_pos.mpr (Nat.choose_pos hw)).ne'
  intro h n hn
  rw [binaryChart_coeff _ _ (by omega), binaryCoeff]
  refine sum_eq_zero fun a _ => ?_
  split
  · exact h a (by omega)
  · rfl

theorem rootLocus_factor (hk : 0 < k) (hkd : k ≤ d) (Y : Arr ℝ (format d)) :
    rootLocus (d-k+1) Y ↔ Symmetric Y ∧ ∃ (z : Circle) (g : ℕ → ℝ), ∀ x y : ℝ,
      binaryEval Y (framePoint z x y) =
        x^(d-k+1) * ∑ j ∈ range k, g j * x^(k-1-j) * y^j := by
  unfold rootLocus
  simp only [binaryChart_factor (show d-k+1 ≤ d by omega), show d-(d-k+1) = k-1 by omega,
    Nat.sub_add_cancel hk]

theorem rootLocus_split (hk : 0 < k) (hkd : k ≤ d) (c : ℂ)
    (hY : Symmetric Y) {z : Circle} (hz : X^(d-k+1) ∣ binaryChart Y z) :
    sqF (T d c - Y) =
      Complex.normSq c * binTail d k +
      ↑((d-1).choose (k-1)) * (c * (z : ℂ)^d * Complex.I^k).re^2 +
      sqF (Y - trunc (fun _ => z) c k) := by
  have hu := fun _ : Fin d => Circle.norm_coe z
  rw [trunc_split hu c ((binaryChart_support hk hkd hY z).mp hz),
    trunc_error (by omega) hu c hk, prod_const, card_univ, Fintype.card_fin]

theorem rootLocus_trunc (hk : 0 < k) (hkd : k ≤ d) (c : ℂ) (z : Circle) :
    rootLocus (d-k+1) (trunc (fun _ : Fin d => z) c k) := by
  have hs : Symmetric (trunc (fun _ : Fin d => z) c k) := fun p => reorder_trunc p _ c k
  refine ⟨hs, z, (binaryChart_support hk hkd hs z).mpr ?_⟩
  intro a ha
  simp only [rot_trunc (fun _ => Circle.norm_coe z), ite_eq_right ha.not_gt]

theorem symmetric_nearest_iff (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d) :
    Nearest c k Y ∧ Symmetric Y ↔ ∃ z : Circle, admissible c k (fun _ : Fin d => z) ∧
      Y = trunc (fun _ => z) c k := by
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨u, ha, rfl⟩ := (nearest_iff hc hk hkd Y).mp h
    let i : Fin d := ⟨0, by omega⟩
    have he := (symmetric_iff hc hk hkd ha).mp hs
    refine ⟨u i, ?_, trunc_sign (fun j => he j i) (fun _ => Circle.norm_coe (u i)) c k⟩
    rw [admissible_iff hc, ← (admissible_iff hc u k).mp ha]
    refine prod_congr rfl fun j _ => ?_
    exact Circle.ext (by rw [Circle.coe_pow, Circle.coe_pow, he i j])
  rintro ⟨z, hz, rfl⟩
  exact ⟨(nearest_iff hc hk hkd _).mpr ⟨_, hz, rfl⟩, fun p => reorder_trunc p _ c k⟩

theorem rootLocus_lower (hk : 0 < k) (hkd : k ≤ d) (c : ℂ) (h : rootLocus (d-k+1) Y) :
    Complex.normSq c * binTail d k ≤ sqF (T d c - Y) := by
  obtain ⟨hs, z, hz⟩ := h
  rw [rootLocus_split hk hkd c hs hz]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (sqF_nonneg _)

theorem rootLocus_nearest (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d) :
    rootLocus (d-k+1) Y ∧ sqF (T d c - Y) = Complex.normSq c * binTail d k ↔
      Nearest c k Y ∧ Symmetric Y := by
  constructor
  · rintro ⟨⟨hs,z,hz⟩, he⟩
    rw [rootLocus_split hk hkd.le c hs hz] at he
    have hn := sqF_nonneg (Y - trunc (fun _ => z) c k)
    have hp : 0 < (↑((d-1).choose (k-1)) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have ha := mul_nonneg hp.le (sq_nonneg (c * (z : ℂ)^d * Complex.I^k).re)
    refine (symmetric_nearest_iff hc hk hkd).mpr ⟨z, ?_, ?_⟩
    · rw [admissible, prod_const, card_univ, Fintype.card_fin]
      by_contra hne
      have := mul_pos hp (sq_pos_of_ne_zero hne)
      linarith only [this, he, hn]
    exact sub_eq_zero.mp ((sqF_eq_zero _).mp (by linarith only [hn, ha, he]))
  intro h
  obtain ⟨z, _, rfl⟩ := (symmetric_nearest_iff hc hk hkd).mp h
  exact ⟨rootLocus_trunc hk hkd.le c z, h.1.2⟩

theorem bombieriDist_level (c : ℂ) (k : ℕ) (hY : Symmetric Y) :
    bombieriDist (T d c) Y = ‖c‖ * Real.sqrt (binTail d k) ↔
      sqF (T d c - Y) = Complex.normSq c * binTail d k := by
  have hb : 0 ≤ binTail d k := by unfold binTail; positivity
  rw [bombieriDist_eq (fun p => reorder_T p c) hY,
    ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _),
    ← Complex.normSq_eq_norm_sq, Real.sqrt_inj (sqF_nonneg _) (mul_nonneg
      (Complex.normSq_nonneg _) hb)]

theorem bombieri_nearest_iff (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d) :
    rootLocus (d-k+1) Y ∧ bombieriDist (T d c) Y = ‖c‖ * Real.sqrt (binTail d k) ↔
      Nearest c k Y ∧ Symmetric Y := by
  rw [← rootLocus_nearest hc hk hkd]
  exact and_congr_right fun h => bombieriDist_level c k h.1

/-- The whole nearest set is the symmetric part of the unconstrained
border-rank nearest set, so the number here counts distinct forms. -/
theorem bombieri_nearest_card (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d) :
    Nat.card {Y : Arr ℝ (format d) // rootLocus (d-k+1) Y ∧
      bombieriDist (T d c) Y = ‖c‖ * Real.sqrt (binTail d k)} = d := by
  simp only [bombieri_nearest_iff hc hk hkd]
  exact symmetric_nearest_card hc hk hkd

theorem bombieri_minimum (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d) :
    IsLeast {b : ℝ | ∃ Y : Arr ℝ (format d), rootLocus (d-k+1) Y ∧
      bombieriDist (T d c) Y = b} (‖c‖ * Real.sqrt (binTail d k)) := by
  have hp := bombieri_nearest_card hc hk hkd
  have hn := Nat.card_pos_iff.mp (hp.symm ▸ (show 0 < d by omega))
  obtain ⟨Y, hy⟩ := hn.1
  refine ⟨⟨Y,hy⟩, ?_⟩
  rintro _ ⟨Z,hZ,rfl⟩
  rw [bombieriDist_eq (fun p => reorder_T p c) hZ.1, ← Real.sqrt_sq (norm_nonneg c),
    ← Real.sqrt_mul (sq_nonneg _), ← Complex.normSq_eq_norm_sq]
  exact Real.sqrt_le_sqrt (rootLocus_lower hk hkd.le c hZ)

/-- The root in the distinguished frame of a closest form has exactly
the prescribed multiplicity. -/
theorem bombieri_root_order (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d)
    (hY : rootLocus (d-k+1) Y) (he : bombieriDist (T d c) Y = ‖c‖ * Real.sqrt (binTail d k)) :
    ∃ z : Circle, X^(d-k+1) ∣ binaryChart Y z ∧ ¬X^(d-k+2) ∣ binaryChart Y z := by
  obtain ⟨z, hz, rfl⟩ := (symmetric_nearest_iff hc hk hkd).mp
    ((bombieri_nearest_iff hc hk hkd).mp ⟨hY,he⟩)
  let u := fun _ : Fin d => (z : ℂ)
  have hu : ∀ i, ‖u i‖ = 1 := fun _ => Circle.norm_coe z
  refine ⟨z, (binaryChart_support hk hkd.le hY.1 z).mpr ?_, ?_⟩
  · intro a ha
    simp only [rot_trunc (fun _ => Circle.norm_coe z), ite_eq_right ha.not_gt]
  intro h
  have h0 := X_pow_dvd_iff.mp h (d-k+1) (by omega)
  have h1 := phase_pair hu c (k-1)
  change (c * (∏ i, u i) * Complex.I^k).re = 0 at hz
  rw [Nat.sub_add_cancel hk, hz, zero_pow (by decide : 2 ≠ 0), add_zero] at h1
  have hn : (c * (∏ i, u i) * Complex.I^(k-1)).re ≠ 0 := by
    intro h'
    rw [h', zero_pow (by decide : 2 ≠ 0)] at h1
    exact (Complex.normSq_pos.mpr hc).ne h1
  rw [binaryChart_coeff _ _ (by omega), show d-(d-k+1) = k-1 by omega,
    binaryCoeff, rot_trunc hu] at h0
  simp only [rot_T] at h0
  rw [sum_weight d (fun j => if j = k-1 then
    (if j < k then (c * (∏ i, u i) * Complex.I^j).re else 0) else 0)] at h0
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, ite_eq_left (show k-1 < d+1 by omega),
    ite_eq_left (show k-1 < k by omega)] at h0
  exact (mul_ne_zero (Nat.cast_pos.mpr (Nat.choose_pos (by omega : k-1 ≤ d))).ne' hn) h0

end FlatteningBorderRank.RealExample
end
end
