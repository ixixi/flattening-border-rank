module

public import FlatteningBorderRank.Algebra.CapDefs

/-! # Centering and target phases for the finite-cap chart -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

variable {d k : ℕ} {y : Fin k → ℝ}

theorem capCenter_sum (hk : 2 ≤ k) (y : Fin k → ℝ) : ∑ i, capCenter y i = 0 := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [capCenter, sum_sub_distrib, mul_div_cancel₀ _ h]

theorem capCenter_eq (hc : ∑ i, y i = 0) : capCenter y = y := by
  exact funext fun i => by simp only [capCenter, hc, zero_div, sub_zero]

theorem capCenter_inj (hi : Function.Injective y) : Function.Injective (capCenter y) :=
  fun _ _ h => hi (sub_left_inj.mp h)

theorem capCenter_den (y : Fin k → ℝ) (j : Fin k) :
    nodeDen (capCenter y) j = nodeDen y j := by
  simp only [nodeDen, capCenter, sub_sub_sub_cancel_right]

theorem capCenter_sq (hk : 2 ≤ k) (y : Fin k → ℝ) :
    (∑ i, capCenter y i ^ 2) + (∑ i, y i)^2 / (k : ℝ) = ∑ i, y i ^ 2 := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [capCenter, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem capL_center (hk : 2 ≤ k) (d : ℕ) (t : ℝ) (x : CapVars k) :
    capL d k t (capCenter x.1, x.2) =
    capL d k t x - ↑(d.choose (k+1)) * ((∑ i, x.1 i)^2 / (k : ℝ)) := by
  simp only [capL, capHigh, capRest, capWeight, scaledWeight, capLow, capCenter_eq (capCenter_sum hk _),
    capCenter_sum hk, zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, add_zero,
    add_sub_cancel_right]

theorem capG_center (hk : 2 ≤ k) (d : ℕ) (t : ℝ) (x : CapVars k) (j : Fin k) :
    capG d k t (capCenter x.1, x.2) j = capG d k t x j := by
  simp only [capG, capWeight, scaledWeight, capLow, capCenter_eq (capCenter_sum hk _)]

theorem capPhase_top (k : ℕ) (p : ℝ) : capPhase k p (k-1) = Real.sqrt (1-p^2) := by
  simp only [capPhase, show k-1+3*(k-1) = 2*(2*(k-1)) by omega,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2), pow_mul, neg_sq, one_pow,
    Nat.mul_mod_right, ite_true, one_mul]

theorem capPhase_next (hk : 2 ≤ k) (p : ℝ) : capPhase k p k = p := by
  simp only [capPhase, show (k+3*(k-1))/2 = 2*(k-1) by omega,
    show (k+3*(k-1))%2 ≠ 0 by omega, ite_false, pow_mul, neg_sq, one_pow, one_mul]

theorem capPhase_two (k : ℕ) (p : ℝ) (m : ℕ) :
    capPhase k p (m+2) = -capPhase k p m := by
  simp only [capPhase, show (m+2+3*(k-1))/2 = (m+3*(k-1))/2 + 1 by omega,
    show (m+2+3*(k-1))%2 = (m+3*(k-1))%2 by omega, pow_succ, mul_neg, mul_one, neg_mul]

theorem capPhase_eq (hk : 2 ≤ k) {p : ℝ} {c : ℂ} {u : Fin d → Circle}
    (ht : gapPhase c u (k-1) = Real.sqrt (1-p^2)) (hs : gapPhase c u k = p) (m : ℕ) :
    capPhase k p m = gapPhase c u m := by
  have h (r : ℕ) : capPhase k p (k-1+r) = gapPhase c u (k-1+r) ∧
      capPhase k p (k-1+r+1) = gapPhase c u (k-1+r+1) := by
    induction r with
    | zero => simp only [Nat.add_zero, Nat.sub_add_cancel (show 1 ≤ k by omega),
        capPhase_top, capPhase_next hk, hs, ht, and_self]
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k-1+(r+1)+1 = k-1+r+2 by omega, capPhase_two, gapPhase_two, ih.1]
  suffices he : ∀ r : ℕ, capPhase k p (m+2*r) = gapPhase c u (m+2*r) →
      capPhase k p m = gapPhase c u m by
    apply he k
    simpa only [show k-1+(m+k+1) = m+2*k by omega] using (h (m+k+1)).1
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show m+2*(r+1) = m+2*r+2 by omega, capPhase_two, gapPhase_two, neg_inj]
    exact ih

theorem capPhase_neg (k : ℕ) (p : ℝ) (m : ℕ) :
    capPhase k (-p) m = (-1 : ℝ)^(m+(k-1)) * capPhase k p m := by
  unfold capPhase
  dsimp only
  split
  · next h => rw [Even.neg_one_pow (by rw [Nat.even_iff]; omega : Even (m+(k-1))), neg_sq, one_mul]
  · next h => rw [Odd.neg_one_pow (by rw [Nat.odd_iff]; omega : Odd (m+(k-1)))]
              ring

end FlatteningBorderRank.RealExample
end
end
