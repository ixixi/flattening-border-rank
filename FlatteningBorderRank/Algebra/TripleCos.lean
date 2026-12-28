module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Spreading a fixed angle over an increasing number of slots -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Filter Real
open scoped Topology

theorem tripleCos (x : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - cos (x/n) ^ n)) atTop (𝓝 (x^2 / 2)) := by
  by_cases hne : x = 0
  · simp [hne]
  have hx : Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (n:ℝ) * (n * (1 - cos (x/n)))) atTop (𝓝 (x^2 / 2)) := by
    have hm : Tendsto (fun n : ℕ => x / n / 2) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hx.div_const 2, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_ne_zero (div_ne_zero hne (by positivity)) two_ne_zero
    have h := tendsto_sin_div_nhdsNE_zero.comp hm
    simp only [Function.comp_def] at h
    have h' := (h.pow 2).const_mul (x^2/2)
    rw [one_pow, mul_one] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hcos : cos (x/n) = 1 - 2 * sin (x/n/2)^2 := by
      have h := cos_two_mul' (x/n/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
      linarith [sin_sq_add_cos_sq (x/n/2)]
    rw [hcos]
    field_simp
    ring
  have hc : ∀ᶠ n : ℕ in atTop, 0 < cos (x / n) := by
    have h := ((Real.hasDerivAt_cos 0).continuousAt.tendsto).comp hx
    rw [cos_zero] at h
    exact h.eventually (lt_mem_nhds zero_lt_one)
  have h0 : Tendsto (fun n : ℕ => (n:ℝ) * (1 - cos (x/n))) atTop (𝓝 0) := by
    apply (ht.div_atTop tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (by positivity)
  have hb := ht.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub h0)
  rw [sub_zero, mul_one] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ht ?_ ?_
  · filter_upwards [hc] with n hn
    let y := cos (x / n)
    have hy : y ≤ 1 := cos_le_one _
    have hk : 1 - (n:ℝ) * (1-y) ≤ y^n := by
      linarith [one_add_mul_sub_le_pow (show -1 ≤ y by change 0 < y at hn; linarith) n]
    have hp : 1 + (n:ℝ) * (1-y) ≤ (y⁻¹)^n := by
      have ht : 0 < y := hn
      have h : 1 - y ≤ y⁻¹ - 1 := by
        rw [le_sub_iff_add_le, ← one_div, le_div_iff₀ ht]
        nlinarith [sq_nonneg (y-1)]
      linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n),
        one_add_mul_sub_le_pow (show -1 ≤ y⁻¹ by linarith [inv_pos.mpr ht]) n]
    rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hn _)] at hp
    have ha := mul_le_mul_of_nonneg_left hk
      (show 0 ≤ (n:ℝ) * (1-y) by exact mul_nonneg (by positivity) (sub_nonneg.mpr hy))
    change n * (n * (1-y)) * (1 - n * (1-y)) ≤ n * (1-y^n)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · filter_upwards [hc] with n hn
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    linarith [one_add_mul_sub_le_pow (show -1 ≤ cos (x/n) by linarith) n]

end FlatteningBorderRank.RealExample
