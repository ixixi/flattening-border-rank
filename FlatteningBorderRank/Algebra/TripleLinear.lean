module

public import FlatteningBorderRank.Algebra.TripleSpread

/-! # The leading cost at a cap proportional to the order -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Real Filter Topology

variable {d : ℕ} {A r b c a : ℝ}

theorem tripleH_le (ha : 0 < a) {x y : ℂ} (hf : tripleFeasible x y) (u v : ℝ) :
    tripleH a ≤ tripleV x y u v ^ 2 + 2/a * (3 - tripleS x y u v) := by
  refine csInf_le ⟨0, ?_⟩ ⟨x,y,u,v,hf,rfl⟩
  rintro _ ⟨x,y,u,v,hf,rfl⟩
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr (tripleS_le hf u v)))

theorem tripleH_bound (ha : 0 < a) : tripleH a ≤ 2/a := by
  let x : ℂ := 1/2
  have hx : x+x = 1 := by unfold x; ring
  have hf : tripleFeasible x x := by
    unfold tripleFeasible
    rw [hx]
    norm_num [x]
  have hπ : (Circle.exp π : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hπ' : (Circle.exp (-π) : ℂ) = -1 := by
    rw [Circle.exp_neg, Circle.coe_inv, hπ]; simp
  apply (tripleH_le ha hf π (-π)).trans_eq
  rw [tripleV,tripleS,hπ,hπ',hx,Complex.ofReal_neg,show x * ↑π + x * -(π:ℂ) = 0 by ring,
    show x * (-1) + x * (-1) - 1 = -2 by unfold x; ring]
  norm_num

/-- A lower bound uniform in the cap, provided the scaled penalty is large enough. -/
theorem tripleLower (hd : 0 < d) (hA : 0 < A) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hc : 0 ≤ c) (hb : b ≤ c) (hd' : b ≤ (d:ℝ)*(r^6)^2)
    (ha : c-r ≤ (d:ℝ)*(2/A))
    (hf : ∀ x y, tripleFeasible x y → ∀ u v,
      b ≤ tripleV x y u v ^ 2 + c * (3 - tripleS x y u v)) :
    b - (28*c+6)*r ≤ d * tripleMin d A := by
  obtain ⟨w,v,hw,he⟩ := tripleMin_exists hd hA
  let s := ∑ j, w j * (∏ i, (v j i : ℂ)).re
  let Y := weightedSum w v
  rw [← he]
  have h0 : 0 ≤ sqF Y := sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases h : sqF Y ≤ (r^6)^2
  swap
  · apply le_trans _ (mul_le_mul_of_nonneg_left (tripleCost_norm hA w v hw) (Nat.cast_nonneg d))
    have hh : b ≤ d * sqF Y := hd'.trans (mul_le_mul_of_nonneg_left
      (not_le.mp h).le (Nat.cast_nonneg _))
    exact (sub_le_self _ (by positivity)).trans hh
  have h₁ : |s| ≤ 3 := by
    apply (abs_sum_le_sum_abs _ _).trans
    have ht (j : Fin 3) : |w j * (∏ i, (v j i : ℂ)).re| ≤ 1 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hw j)).trans
        ((Complex.abs_re_le_norm _).trans ?_)
      simp [norm_prod]
    simpa using sum_le_sum (s := univ) (fun j _ => ht j)
  rw [abs_le] at h₁
  have hh := mul_le_mul_of_nonneg_right ha (show 0 ≤ 3-s by linarith)
  change _ ≤ d * (sqF Y + 2/A * (3-s))
  by_cases hs : 2+2*r ≤ ∑ j, |w j|
  · obtain ⟨x,y,u,t,hx,hv,ht⟩ := tripleExtract hr hr' h hw hs
    change s ≤ _ at ht
    change _ ≤ d * sqF Y at hv
    have hsr : s ≤ tripleS x y u t + 28*r := by nlinarith
    linarith only [hf x y hx u t, hv, hh, mul_le_mul_of_nonneg_left hsr hc,
      mul_le_mul_of_nonneg_left h₁.1 hr.le]
  · have ht : s ≤ 2+2*r := (tripleCorr w v).trans (not_le.mp hs).le
    linarith only [hb, hh, mul_le_mul_of_nonneg_left ht hc, mul_nonneg hc hr.le,
      mul_nonneg (Nat.cast_nonneg d) h0, mul_le_mul_of_nonneg_left h₁.1 hr.le]

theorem tripleLower_eventually {A : ℕ → ℝ} (hA : ∀ᶠ n : ℕ in atTop, 0 < A n)
    (hc : 0 ≤ c) (hb : b ≤ c)
    (ha : ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in atTop, c-r ≤ (n:ℝ)*(2/A n))
    (hf : ∀ x y, tripleFeasible x y → ∀ u v,
      b ≤ tripleV x y u v ^ 2 + c * (3 - tripleS x y u v)) {z : ℝ} (hz : z < b) :
    ∀ᶠ n : ℕ in atTop, z < (n:ℝ) * tripleMin n (A n) := by
  have ht : 0 < 28*c+6 := by positivity
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/4)
    (div_pos (sub_pos.mpr hz) ht))
  rw [lt_min_iff, lt_div_iff₀ ht] at hr'
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (show 0 < (r^6)^2 by positivity)
  filter_upwards [eventually_gt_atTop 0, hA, ha r hr, h.eventually (eventually_ge_atTop b)]
    with n hn hA hn' h'
  exact lt_of_lt_of_le (by linarith [hr'.2]) (tripleLower hn hA hr hr'.1.le hc hb h' hn' hf)

theorem tripleLinear {A : ℕ → ℝ} (hA : ∀ᶠ n : ℕ in atTop, 0 < A n) (ha : 0 < a)
    (ht : Tendsto (fun n : ℕ => A n / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n:ℝ) * tripleMin n (A n)) atTop (𝓝 (tripleH a)) := by
  have hc : Tendsto (fun n : ℕ => (n:ℝ)*(2/A n)) atTop (𝓝 (2/a)) := by
    apply ((tendsto_const_nhds (x := (2:ℝ))).div ht ha.ne').congr'
    filter_upwards with n
    rw [Pi.div_apply, div_div_eq_mul_div]
    ring
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    exact tripleLower_eventually hA (by positivity : 0 ≤ 2/a) (tripleH_bound ha)
      (fun r hr => (hc.eventually (lt_mem_nhds (show 2/a-r < 2/a by linarith))).mono
        (fun _ h => h.le)) (fun _ _ h => tripleH_le ha h) hb
  · intro b hb
    unfold tripleH at hb
    have hs : {c | ∃ (x y : ℂ) (u v : ℝ), tripleFeasible x y ∧
        tripleV x y u v ^ 2 + 2/a * (3 - tripleS x y u v) = c}.Nonempty :=
      ⟨_,0,0,0,0,by simp [tripleFeasible],rfl⟩
    obtain ⟨_, ⟨x,y,u,v,hf,rfl⟩,h⟩ := exists_lt_of_csInf_lt hs hb
    have h₁ := (tripleSpread_limit x y u v).add
      ((hc.comp (tendsto_add_atTop_nat 1)).mul_const (3-tripleS x y u v))
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h₁.eventually (gt_mem_nhds h))
    filter_upwards [eventually_gt_atTop (N+1), hA] with n hn hAn
    cases n with
    | zero => omega
    | succ n =>
      have h₂ := hN n (by omega)
      simp only [Function.comp_apply, Nat.cast_succ] at h₂ ⊢
      apply lt_of_le_of_lt _ h₂
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (tripleSpread_le (by omega) hAn hf u v) (by positivity)

end FlatteningBorderRank.RealExample
