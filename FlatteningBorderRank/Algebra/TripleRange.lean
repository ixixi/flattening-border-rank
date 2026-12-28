module

public import FlatteningBorderRank.Algebra.TripleSymLinear
public import FlatteningBorderRank.Algebra.TripleLinear

/-! # Uniform symmetry breaking below a strict trial ratio -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {A r a : ℝ} {d : ℕ}

theorem tripleMin_uniform (hr : 0 < r) :
    ∀ᶠ d : ℕ in atTop, ∀ A : ℝ, 0 < A → tripleMin d A < r := by
  let x := 2*π/3
  have hx : cos x = -1/2 := by rw [show x = π-π/3 by unfold x; ring,cos_pi_sub,cos_pi_div_three]; ring
  have hy : cos (2*x) = -1/2 := by rw [cos_two_mul,hx]; norm_num
  have h (y : ℝ) : Tendsto (fun n : ℕ => 1-cos (y/n)^n) atTop (𝓝 0) := by
    apply ((tripleCos y).div_atTop tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)
  have hu := ((h x).const_mul 2).add (h (2*x))
  rw [mul_zero,add_zero] at hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds hr))
  filter_upwards [eventually_gt_atTop (N+1)] with d hd A hA
  cases d with
  | zero => omega
  | succ n =>
    refine (tripleTrial (by omega) hA x).trans_lt ?_
    rw [hx,hy]
    have hle := hN n (by omega)
    linarith

theorem tripleStrict (hd : 6 ≤ d) (hA : 0 < A) (hr : 0 < r) (hr' : r ≤ 1/4)
    (he : tripleMin d A < (r^6)^2) (hb : A * tripleMin d A < 2*(1-2*r)) :
    tripleMin d A < tripleSymMin d A ∧
      ∀ c : ℂ, c ≠ 0 → ∀ Y : Arr ℝ (format d), CapMinimum c 3 A Y → ¬ Symmetric Y := by
  have h : tripleMin d A < tripleSymMin d A := by
    by_contra! hn
    exact hb.not_ge ((tripleSym_floor (by omega) hA hr hr' (hn.trans he.le)).trans
      (mul_le_mul_of_nonneg_left hn hA.le))
  refine ⟨h,fun c hc Y hm => ?_⟩
  rcases le_total (A*r) 1 with h₁|h₁
  · apply tripleAsymmetric hd hc hA hr.le h₁ h _ hm
    have hh := pow_le_pow_of_le_one hr.le (by linarith) (by decide : 1 ≤ 6)
    rw [pow_one] at hh
    nlinarith [pow_le_pow_left₀ (by positivity) hh 2]
  · apply tripleAsymmetric hd hc hA (inv_nonneg.mpr hA.le) (mul_inv_cancel₀ hA.ne').le h _ hm
    have h₂ : A⁻¹ ≤ r := (inv_le_iff_one_le_mul₀ hA).mpr (by linarith)
    apply lt_of_mul_lt_mul_left _ hA.le
    rw [show A*(2*A⁻¹-(A⁻¹)^2) = 2-A⁻¹ by field_simp]
    linarith

/-- Strictness of one limiting trial excludes even symmetric outputs,
uniformly down to arbitrarily small positive caps. -/
theorem tripleRange (ha : 0 < a) (h : tripleH a < 2/a) :
    ∀ᶠ d : ℕ in atTop, ∀ A : ℝ, 0 < A → A ≤ a*d →
      tripleMin d A < tripleSymMin d A ∧
      ∀ c : ℂ, c ≠ 0 → ∀ Y : Arr ℝ (format d), CapMinimum c 3 A Y → ¬ Symmetric Y := by
  unfold tripleH at h
  have hs : {c | ∃ (x y : ℂ) (u v : ℝ), tripleFeasible x y ∧
      tripleV x y u v ^ 2 + 2/a * (3 - tripleS x y u v) = c}.Nonempty :=
    ⟨_,0,0,0,0,by simp [tripleFeasible],rfl⟩
  obtain ⟨_, ⟨x,y,u,v,hf,rfl⟩,ht⟩ := exists_lt_of_csInf_lt hs h
  have hl : a*tripleV x y u v ^ 2 + 2*(3-tripleS x y u v) < 2 := by
    field_simp at ht; linarith
  obtain ⟨r,hr,h₁⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/4)
    (show 0 < (2-(a*tripleV x y u v ^ 2 + 2*(3-tripleS x y u v)))/4 by linarith))
  rw [lt_min_iff] at h₁
  have hu := (tripleSpread_limit x y u v).const_mul a
  have hb : a * tripleV x y u v ^ 2 < 2*(1-2*r)-2*(3-tripleS x y u v) := by linarith [h₁.2]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds hb))
  filter_upwards [eventually_gt_atTop (N+6),tripleMin_uniform (by positivity : 0 < (r^6)^2)]
    with d hd he A hA hA'
  refine tripleStrict (by omega) hA hr h₁.1.le (he A hA) ?_
  cases d with
  | zero => omega
  | succ n =>
    have hh := hN n (by omega)
    change a * (((n:ℝ)+1)*tripleSpread x y u v n) < _ at hh
    have hle := mul_le_mul_of_nonneg_left (tripleSpread_le (by omega : 0 < n) hA hf u v) hA.le
    rw [mul_add,← mul_assoc A,mul_div_cancel₀ _ hA.ne'] at hle
    rw [Nat.cast_succ] at hA'
    rcases le_total 0 (tripleSpread x y u v n) with hp|hp
    · linarith only [hh,hle,mul_le_mul_of_nonneg_right hA' hp]
    · linarith only [hle,hb,mul_nonpos_of_nonneg_of_nonpos hA.le hp,
        mul_nonneg ha.le (sq_nonneg (tripleV x y u v))]

theorem tripleThreshold_bound (ha : 0 < a) (h : tripleH a < 2/a) :
    ∀ᶠ d : ℕ in atTop, a < tripleThreshold d / d := by
  filter_upwards [eventually_ge_atTop 18,tripleRange ha h] with d hd hr
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < d))]
  by_contra! hle
  obtain ⟨_,⟨hA,he⟩,_⟩ := tripleThreshold_min hd
  have hu := (hr _ hA hle).1
  rw [tripleMin,tripleSymMin,he] at hu
  exact lt_irrefl _ hu

end FlatteningBorderRank.RealExample
