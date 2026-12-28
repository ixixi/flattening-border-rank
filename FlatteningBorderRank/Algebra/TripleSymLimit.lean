module

public import FlatteningBorderRank.Algebra.TripleMLimit
public import FlatteningBorderRank.Algebra.TripleSymLinear
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Saturating all correlations in the small-cap symmetric limit -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

theorem tripleRounded (x : ℝ) :
    ∃ θ : ℕ → ℝ, (∀ d : ℕ, 0 < d → cos (d*θ d) = -1) ∧
      Tendsto (fun d : ℕ => √(d:ℝ)*θ d) atTop (𝓝 x) := by
  let k := fun d : ℕ => ⌊x*√(d:ℝ)/(2*π)⌋
  let θ := fun d : ℕ => ((k d:ℝ)*(2*π)+π)/d
  refine ⟨θ,fun d hd => ?_,?_⟩
  · unfold θ
    rw [mul_div_cancel₀ _ (by positivity)]
    exact cos_int_mul_two_pi_add_pi _
  have h : Tendsto (fun d : ℕ => π/√(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by positivity
  have hl := (le_div_iff₀ (by positivity : 0 < 2*π)).mp (Int.floor_le (x*√(n:ℝ)/(2*π)))
  have hu := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp (Int.lt_floor_add_one (x*√(n:ℝ)/(2*π)))
  change _ * _ ≤ _ at hl
  rw [Real.dist_eq,le_div_iff₀ (by positivity)]
  conv => lhs; arg 2; rw [← abs_of_pos (sqrt_pos.2 hn')]
  rw [← abs_mul,sub_mul,show √(n:ℝ)*θ n * √n = (k n:ℝ)*(2*π)+π by
    rw [mul_right_comm,← sq,sq_sqrt hn'.le]
    exact mul_div_cancel₀ _ hn'.ne']
  unfold k
  rw [abs_le]
  constructor <;> linarith

theorem tripleGauss {θ : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (ht : Tendsto (fun d : ℕ => √(d:ℝ)*θ d) atTop (𝓝 x)) :
    Tendsto (fun d : ℕ => cos (θ d)^d) atTop (𝓝 (exp (-x^2/2))) := by
  have h₀ : Tendsto θ atTop (𝓝 0) := by
    apply (ht.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (by positivity : √(n:ℝ) ≠ 0)
  have h₁ : Tendsto (fun d => θ d/2) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h₀.div_const 2,?_⟩
    filter_upwards [ht.eventually (lt_mem_nhds hx)] with n hn
    exact div_ne_zero (right_ne_zero_of_mul hn.ne') two_ne_zero
  have hu := ((ht.mul (tendsto_sin_div_nhdsNE_zero.comp h₁)).pow 2).neg.div_const 2
  rw [mul_one] at hu
  have hg : Tendsto (fun d : ℕ => (d:ℝ)*(cos (θ d)-1)) atTop (𝓝 (-x^2/2)) := by
    apply hu.congr'
    filter_upwards [h₁.eventually self_mem_nhdsWithin] with n hn
    change θ n / 2 ≠ 0 at hn
    have hn' : θ n ≠ 0 := by intro h; simp [h] at hn
    have hc := cos_two_mul' (θ n / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
    simp only [Function.comp_def,mul_pow,sq_sqrt (Nat.cast_nonneg n)]
    rw [show cos (θ n) = 1-2*sin (θ n/2)^2 by linarith [sin_sq_add_cos_sq (θ n/2)]]
    field_simp
    ring
  simpa using tendsto_one_add_pow_exp_of_tendsto hg

theorem tripleSym_limit {A : ℕ → ℝ} (hA : ∀ᶠ d in atTop, 0 < A d ∧ A d ≤ 5/4) :
    Tendsto (fun d => tripleSymMin d (A d)) atTop (𝓝 tripleInfinity) := by
  let x := √(2*log 2/3)
  have hx : 0 < x := sqrt_pos.mpr (by linarith [log_pos (by norm_num : (1:ℝ)<2)])
  have hx' : x^2 = 2*log 2/3 := sq_sqrt (by linarith [log_pos (by norm_num : (1:ℝ)<2)])
  obtain ⟨θ,hθ,ht⟩ := tripleRounded x
  have hu := tripleGauss hx ht
  rw [hx',show -(2*log 2/3)/2 = -log 2/3 by ring] at hu
  have hv : Tendsto (fun d : ℕ => cos (2*θ d)^d) atTop (𝓝 (tripleBeta^4)) := by
    have he : tripleBeta^4 = exp (-(2*x)^2/2) := by
      rw [tripleBeta,← exp_natCast_mul,mul_pow,hx']
      congr 1; norm_num; ring
    rw [he]
    apply tripleGauss (by positivity)
    simpa only [mul_left_comm] using ht.const_mul 2
  have hw := ((tendsto_const_nhds (x := (3:ℝ))).sub (hu.const_mul 4)).add (hv.const_mul 2)
  rw [show tripleBeta^4 = tripleBeta^3*tripleBeta by ring,tripleBeta_cube,
    show 3-4*exp (-log 2/3)+2*(1/2*tripleBeta) = tripleInfinity by unfold tripleInfinity tripleBeta; ring]
    at hw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tripleM_limit hw
  · filter_upwards [hA,eventually_ge_atTop 18] with d ha hd
    have h₁ := tripleM_numeric.trans_le (tripleM_mono (by decide : 0 < 18) hd)
    have h₂ := (tripleM_close (by omega : 0 < d)).2.trans_lt tripleInfinity_bound.2
    have hr : √(tripleM d) ≤ 4/5 := by
      rw [sqrt_le_iff]; constructor <;> linarith
    have hs := triplePenalty (by omega : 2 ≤ d) ha.1 (sqrt_nonneg (tripleM d))
      (by nlinarith [ha.1,ha.2])
    linarith [sq_sqrt (show 0 ≤ tripleM d by linarith)]
  · filter_upwards [hA,eventually_gt_atTop 0] with d ha hd
    refine (tripleSym_trial hd ha.1 (by norm_num : (0:ℝ) ≤ 1) le_rfl (hθ d hd)).trans_eq ?_
    ring

end FlatteningBorderRank.RealExample
