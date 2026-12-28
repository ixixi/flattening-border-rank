module

public import FlatteningBorderRank.Algebra.CapPair
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # A strict slope inequality for reducing the two weight variables -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real

variable {d : ℕ} {a b θ C : ℝ}

theorem pairSin (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hp : x ≤ π / 2) (hn : n*x ≤ π / 2) :
    n*sin x*cos (n*x) ≤ cos x*sin (n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have hm : n*x ≤ π/2 := by linarith
    have hb := ih hm
    have hc := cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos], hp⟩)
    have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ n*x by positivity) (by linarith [pi_pos])
    rw [add_mul _ 1 x, one_mul, cos_add, sin_add]
    linarith only [mul_le_mul_of_nonneg_left hb hc,
      mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (sq_nonneg (sin x))) hs]

theorem pairHalf (hd : 3 ≤ d) (hθ : 0 < θ) (hp : d*θ ≤ π) :
    cos (d*θ/2) < cos θ ^ (d-1) * cos (d*θ/2 - θ) := by
  have h₃ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have he : θ < π/2 := by nlinarith [pi_pos]
  have hc := cos_pos_of_mem_Ioo (show θ ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], he⟩)
  have hc' : cos θ < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [pi_pos]) hθ
  have hb : 1 + (↑(d-1) : ℝ)*(cos θ-1) < cos θ ^ (d-1) := by
    have h := one_add_mul_self_lt_rpow_one_add (s := cos θ-1) (by linarith) (by linarith)
      (show (1:ℝ) < ↑(d-1) by exact_mod_cast (show 1 < d-1 by omega))
    rwa [add_sub_cancel, rpow_natCast] at h
  let y := d*θ/2 - θ
  have hy : 0 < cos y := cos_pos_of_mem_Ioo ⟨by unfold y; nlinarith [pi_pos],
    by unfold y; linarith⟩
  have hs := pairSin (d-2) (x := θ/2) (by positivity) (by linarith [pi_pos]) (by
    rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; linarith)
  rw [show (↑(d-2) : ℝ)*(θ/2) = y by
    rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; unfold y; ring] at hs
  have ht : (↑(d-2) : ℝ)*(1-cos θ)*cos y ≤ sin θ*sin y := by
    have h := mul_le_mul_of_nonneg_left hs
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ/2 by positivity) (by linarith [pi_pos])))
    rw [show 1-cos θ = 2*sin (θ/2)^2 by
      rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; ring,
      show sin θ = 2*sin (θ/2)*cos (θ/2) by
        rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
    linarith only [h]
  have hh := mul_lt_mul_of_pos_right hb hy
  rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat] at ht
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hh
  change _ < _ * cos y
  rw [show (d:ℝ)*θ/2 = θ + y by unfold y; ring, cos_add]
  linarith only [hh,ht]

theorem pairSlope (hd : 3 ≤ d) (hθ : 0 < θ) (hp : d*θ ≤ π) :
    sin (d*θ)*(1-cos θ ^ d) < (1-cos (d*θ))*cos θ ^ (d-1)*sin θ := by
  have hs := pairHalf hd hθ hp
  have hh := sin_pos_of_pos_of_lt_pi
    (show 0 < (d:ℝ)*θ/2 from by exact half_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hθ)) (by linarith [pi_pos])
  rw [cos_sub] at hs
  rw [show sin (d*θ) = 2*sin (d*θ/2)*cos (d*θ/2) by
         rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)],
      show 1-cos (d*θ) = 2*sin (d*θ/2)^2 by
         rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; ring,
      show cos θ ^ d = cos θ ^ (d-1) * cos θ by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  linarith only [mul_lt_mul_of_pos_left hs hh]

theorem pairStrict (hd : 3 ≤ d) (ha : 0 < a) (hab : a ≤ b) (hθ : 0 < θ)
    (hp : d*θ ≤ π) :
    sin (d*θ)*(a-b*cos θ ^ d) < (a-b*cos (d*θ))*cos θ ^ (d-1)*sin θ := by
  have h₃ : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by nlinarith [pi_pos]⟩
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < (d:ℝ)*θ-θ by nlinarith) (by linarith)
  rw [sin_sub] at hs
  have h := pairSlope hd hθ hp
  rw [show cos θ ^ d = cos θ ^ (d-1) * cos θ by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]] at h ⊢
  linarith only [mul_lt_mul_of_pos_left h ha,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (pow_pos hc (d-1)).le) hs.le]

theorem pairAngle_stationary (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < pairPhase d a b θ) (hm : ∀ x, pairCost d C a b θ ≤ pairCost d C a b x) :
    cos θ ^ (d-1)*sin θ*√(pairPhase d a b θ) = C*sin (d*θ) := by
  have h : IsLocalMin (pairCost d C a b) θ := Filter.Eventually.of_forall hm
  have hx := hasDerivAt_id' θ
  have hr : HasDerivAt (pairPhase d a b) _ θ :=
    (((hx.const_mul (d:ℝ)).cos.const_mul (2*a*b)).const_sub (a^2+b^2))
  have hf := h.hasDerivAt_eq_zero
    ((((hx.cos.pow d).const_mul (2*a*b)).const_sub (a^2+b^2)).sub
      ((hr.sqrt hs.ne').const_mul (2*C)))
  apply mul_left_cancel₀ (show (2:ℝ)*a*b*d ≠ 0 by positivity)
  field_simp at hf
  linarith only [hf]

theorem pairWeight_stationary (hs : 0 < pairPhase d a b θ)
    (hm : IsLocalMin (fun x => pairCost d C x b θ) a) :
    (a-b*cos θ ^ d)*√(pairPhase d a b θ) = C*(a-b*cos (d*θ)) := by
  have hx := hasDerivAt_id' a
  have hr (y : ℝ) := ((hx.pow 2).add_const (b^2)).sub (((hx.const_mul 2).mul_const b).mul_const y)
  have hf := hm.hasDerivAt_eq_zero ((hr (cos θ ^ d)).sub
    (((hr (cos (d*θ))).sqrt hs.ne').const_mul (2*C)))
  change ((_ - _) - _ * (_ / (2 * √(pairPhase d a b θ)))) = 0 at hf
  field_simp at hf
  norm_num at hf
  linarith only [hf]

end FlatteningBorderRank.RealExample
end
end
