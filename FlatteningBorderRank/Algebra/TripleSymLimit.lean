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

theorem tripleSym_range :
    5/4 < 1/√tripleInfinity ∧ 1/√tripleInfinity < 13/10 := by
  have hp := sqrt_pos.mpr tripleInfinity_bound.1
  constructor
  · have hu : √tripleInfinity < 4/5 := by
      rw [sqrt_lt tripleInfinity_bound.1.le (by norm_num)]
      linarith [tripleInfinity_bound.2]
    rw [lt_div_iff₀ hp]
    linarith
  · have hl : 10/13 < √tripleInfinity := by
      rw [lt_sqrt (by norm_num)]
      linarith [tripleM_numeric, (tripleM_close (by decide : 0 < 18)).2]
    rw [div_lt_iff₀ hp]
    linarith

/-- The limsup condition is stated via eventual strict upper bounds.
This also covers caps approaching the endpoint from above. -/
theorem tripleSym_limit_limsup {A : ℕ → ℝ} (hA : ∀ᶠ d in atTop, 0 < A d)
    (hb : ∀ B : ℝ, 1 < B → ∀ᶠ d in atTop, A d * √tripleInfinity < B) :
    Tendsto (fun d => tripleSymMin d (A d)) atTop (𝓝 tripleInfinity) := by
  let B := fun d => max 1 (A d * √tripleInfinity)
  have hB : Tendsto B atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun d =>
      hx.trans_le (le_max_left _ _), fun x hx => ?_⟩
    exact (hb x hx).mono fun _ hd => max_lt hx hd
  let s := fun d => √tripleInfinity / B d
  have hs : Tendsto s atTop (𝓝 √tripleInfinity) := by
    have hv := (tendsto_const_nhds (x := √tripleInfinity)).div hB one_ne_zero
    rw [div_one] at hv
    exact hv
  have hl := ((hs.const_mul 2).mul tripleM_limit.sqrt).sub (hs.pow 2)
  rw [show 2*√tripleInfinity*√tripleInfinity - √tripleInfinity^2 = tripleInfinity by
    linarith [sq_sqrt tripleInfinity_bound.1.le]] at hl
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
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hw
  · filter_upwards [hA,eventually_ge_atTop 2] with d ha hd
    have hp : 0 < B d := zero_lt_one.trans_le (le_max_left _ _)
    have hds : A d * s d ≤ 1 := by
      unfold s
      rw [← mul_div_assoc, div_le_iff₀ hp, one_mul]
      exact le_max_right _ _
    exact triplePenalty hd ha (div_nonneg (sqrt_nonneg _) hp.le) hds
  · filter_upwards [hA,eventually_gt_atTop 0] with d ha hd
    refine (tripleSym_trial hd ha (by norm_num : (0:ℝ) ≤ 1) le_rfl (hθ d hd)).trans_eq ?_
    ring

theorem tripleSym_limit_edge {A : ℕ → ℝ}
    (hA : ∀ᶠ d in atTop, 0 < A d ∧ A d * √tripleInfinity ≤ 1) :
    Tendsto (fun d => tripleSymMin d (A d)) atTop (𝓝 tripleInfinity) :=
  tripleSym_limit_limsup (hA.mono fun _ h => h.1)
    fun _ hB => hA.mono fun _ h => h.2.trans_lt hB

theorem tripleSym_limit {A : ℕ → ℝ} (hA : ∀ᶠ d in atTop, 0 < A d ∧ A d ≤ 5/4) :
    Tendsto (fun d => tripleSymMin d (A d)) atTop (𝓝 tripleInfinity) := by
  apply tripleSym_limit_edge
  filter_upwards [hA] with d h
  exact ⟨h.1, (le_div_iff₀ (sqrt_pos.mpr tripleInfinity_bound.1)).mp
    (h.2.trans tripleSym_range.1.le)⟩

end FlatteningBorderRank.RealExample
