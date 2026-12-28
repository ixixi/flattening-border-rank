module

public import FlatteningBorderRank.Algebra.GapWeights

/-! # A lower bound on every coefficient at every cap -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset

variable {d k : ℕ} {c : ℂ} {A : ℝ}

def capAtom (u : Fin d → Circle) : Arr ℝ (format d) :=
  fun a => ∏ i, dir (u i) (a i)

def capCorr (Y : Arr ℝ (format d)) (u : Fin d → Circle) : ℝ :=
  ∑ a, Y a * capAtom u a

theorem capCorr_target (c : ℂ) (u : Fin d → Circle) :
    capCorr (T d c) u = (c * ∏ i, (u i : ℂ)).re := by
  simpa [capCorr, capAtom, rot, frame, dir, weight] using
    rot_T (fun i => (u i : ℂ)) c 0

theorem capCorr_atom (u v : Fin d → Circle) :
    capCorr (capAtom u) v = ∏ i, along (u i) (v i) := by
  simp only [capCorr, capAtom, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => dir (u i) j * dir (v i) j)]
  simp [Fin.sum_univ_two, along]

theorem capCorr_sub (Y Z : Arr ℝ (format d)) (w : ℝ) (v : Fin d → Circle) :
    capCorr (Y - w • Z) v = capCorr Y v - w * capCorr Z v := by
  simp [capCorr, sub_mul, mul_sum, sum_sub_distrib, mul_assoc]

theorem capAtom_error (Y : Arr ℝ (format d)) (w : ℝ) (u : Fin d → Circle) :
    sqF (Y - w • capAtom u) = sqF Y + w^2 - 2*w*capCorr Y u := by
  have hn : capCorr (capAtom u) u = 1 := by
    rw [capCorr_atom]
    exact prod_eq_one (fun _ _ => dir_unit _)
  conv => rhs; arg 1; arg 2; rw [← mul_one (w^2), ← hn]
  simp only [sqF, capCorr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    sq_abs, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Cancel the other terms in separate slots and set the phase in the spare slot. -/
theorem capCorr_witness (hkd : k < d) (hc : c ≠ 0) (w : Fin k → ℝ)
    (v : Fin k → Fin d → Circle) :
    ∃ u : Fin d → Circle, capCorr (T d c - weightedSum w v) u = ‖c‖ := by
  cases d with
  | zero => omega
  | succ d =>
    let e := Fin.castLE (show k ≤ d by omega)
    let q : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    let y := Function.extend e (fun j => q * v j (e j).succ) (fun _ => (1 : Circle))
    let b := c * ∏ i, (y i : ℂ)
    have hb : ‖b‖ = ‖c‖ := by simp [b, norm_prod]
    have hn := norm_ne_zero_iff.mp (hb.symm ▸ norm_ne_zero_iff.mpr hc : ‖b‖ ≠ 0)
    let z : Circle := ⟨(‖c‖ : ℂ)/b, by
      apply mem_sphere_zero_iff_norm.mpr
      simp [hb, div_self (norm_ne_zero_iff.mpr hc)]⟩
    let u : Fin (d+1) → Circle := Fin.cons (α := fun _ => Circle) z y
    have he (j) : capCorr (capAtom (v j)) u = 0 := by
      rw [capCorr_atom]
      refine prod_eq_zero (mem_univ (e j).succ) ?_
      have hy : y (e j) = q * v j (e j).succ :=
        (Fin.castLE_injective (show k ≤ d by omega)).extend_apply _ _ _
      simp [u, hy, show (q : ℂ) = Complex.I from rfl, Circle.coe_mul, along, dir, Complex.mul_re, Complex.mul_im]
      ring
    have hz : capCorr (weightedSum w v) u = 0 := by
      simp only [capCorr, weightedSum, sum_mul]
      rw [sum_comm]
      simpa only [capCorr, capAtom, mul_sum, mul_assoc, mul_zero, sum_const_zero]
        using sum_congr (s₁ := univ) (s₂ := univ) rfl
          (fun j _ => congrArg (w j * ·) (he j))
    refine ⟨u, ?_⟩
    rw [show capCorr (T _ c - weightedSum w v) u =
      capCorr (T _ c) u - capCorr (weightedSum w v) u by
        simp [capCorr, sub_mul, sum_sub_distrib], hz, sub_zero, capCorr_target]
    simp only [u, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, show (z : ℂ) = (‖c‖ : ℂ)/b from rfl]
    rw [mul_left_comm, ← show b = c * ∏ i, (y i : ℂ) from rfl, div_mul_cancel₀ _ hn,
      Complex.ofReal_re]

theorem capCorr_bound {m w r : ℝ} (hm : |w| < m)
    (h : ∀ x : ℝ, |x| ≤ m → w^2 - 2*w*r ≤ x^2 - 2*x*r) :
    w^2 - 2*w*r > -m^2 := by
  have ha := abs_lt.mp hm
  have hp : 0 < m := (abs_nonneg _).trans_lt hm
  have hu : 2*r ≤ w+m := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ha.2)
    nlinarith only [h m (abs_of_pos hp).le]
  have hl : w-m ≤ 2*r := by
    apply le_of_mul_le_mul_left _ (show 0 < w+m by linarith)
    nlinarith only [h (-m) (by rw [abs_neg, abs_of_pos hp])]
  rcases le_total 0 w with hw|hw
  · nlinarith only [mul_le_mul_of_nonneg_right hu hw, mul_lt_mul_of_pos_left ha.2 hp]
  · nlinarith only [mul_le_mul_of_nonpos_right hl hw, mul_lt_mul_of_pos_left ha.1 hp]

/-- Every term of any optimal representation has coefficient at least the smaller
of the cap and the amplitude. This holds even at the exact rank budget. -/
theorem gap_weight_lower (hkd : k ≤ d) (hc : c ≠ 0)
    {w : Fin k → ℝ} {v : Fin k → Fin d → Circle}
    (hw : ∀ j, |w j| ≤ A * ‖c‖) (he : gapError c k (weightedSum w v) = gap d k c A)
    (j : Fin k) : min A 1 * ‖c‖ ≤ |w j| := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    let m := min A 1 * ‖c‖
    have hmc : m ≤ ‖c‖ := mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)
    have hma : m ≤ A * ‖c‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    let Y := T d c - weightedSum (w ∘ j.succAbove) (v ∘ j.succAbove)
    have split (s : Fin (k+1) → ℝ) (z : Fin (k+1) → Fin d → Circle)
        (hs : ∀ i, i ≠ j → s i = w i) (hz : ∀ i, i ≠ j → z i = v i) :
        T d c - weightedSum s z = Y - s j • capAtom (z j) := by
      funext a
      simp only [Y, weightedSum, capAtom, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply]
      rw [Fin.sum_univ_succAbove _ j]
      simp only [hs _ (Fin.succAbove_ne _ _), hz _ (Fin.succAbove_ne _ _)]
      ring
    by_contra! h
    have hp : 0 < m := (abs_nonneg _).trans_lt h
    have hA : 0 ≤ A := by
      exact nonneg_of_mul_nonneg_left (hp.le.trans hma) (norm_pos_iff.mpr hc)
    have hmin (x : ℝ) (hx : |x| ≤ m) (u : Fin d → Circle) :
        w j ^ 2 - 2*w j*capCorr Y (v j) ≤ x^2 - 2*x*capCorr Y u := by
      let s := Function.update w j x
      let z := Function.update v j u
      have hb (i) : |s i| ≤ A * ‖c‖ := by
        by_cases hi : i = j
        · simpa [s,hi] using hx.trans hma
        · simpa [s,hi] using hw i
      have hg : gap d (k+1) c A ≤ gapError c (k+1) (weightedSum s z) :=
        (gap_min d (k+1) c hA).2 ⟨s,z,hb,rfl⟩
      rw [← he, gapError, gapError, sub_le_sub_iff_right,
        div_le_div_iff_of_pos_right (Complex.normSq_pos.mpr hc),
        split w v (fun _ _ => rfl) (fun _ _ => rfl),
        split s z (fun _ hi => Function.update_of_ne hi _ _) (fun _ hi => Function.update_of_ne hi _ _),
        capAtom_error, capAtom_error] at hg
      simp only [s,z,Function.update_self] at hg
      linarith
    obtain ⟨u,hu⟩ := capCorr_witness (show k < d by omega) hc (w ∘ j.succAbove) (v ∘ j.succAbove)
    have hh := hmin m (abs_of_pos hp).le u
    change capCorr Y u = _ at hu
    rw [hu] at hh
    nlinarith only [hh, capCorr_bound h (fun x hx => hmin x hx (v j)),
      mul_le_mul_of_nonneg_left hmc hp.le]

theorem gap_small_saturation (hkd : k ≤ d) (hc : c ≠ 0) (hA : A ≤ 1)
    {w : Fin k → ℝ} {v : Fin k → Fin d → Circle}
    (hw : ∀ j, |w j| ≤ A * ‖c‖) (he : gapError c k (weightedSum w v) = gap d k c A)
    (j : Fin k) : |w j| = A * ‖c‖ := by
  exact le_antisymm (hw j) (by simpa [min_eq_left hA] using gap_weight_lower hkd hc hw he j)

end FlatteningBorderRank.RealExample
end
end
