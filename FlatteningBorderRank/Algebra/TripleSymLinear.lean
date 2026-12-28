module

public import FlatteningBorderRank.Algebra.TripleBreak
public import FlatteningBorderRank.Algebra.TripleSlot
public import FlatteningBorderRank.Algebra.TripleCos

/-! # The leading symmetric cost for a linearly growing cap -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {A r a : ℝ} {d : ℕ}

theorem tripleSym_mass (hd : 2 ≤ d) (hr : 0 < r) (hr' : r ≤ 1/4)
    {w : Fin 3 → ℝ} {z : Fin 3 → Circle} (hw : ∀ j, |w j| ≤ 1)
    (he : sqF (weightedSum w (fun j (_ : Fin d) => z j)) ≤ (r^6)^2) :
    ∑ j, |w j| < 2+2*r := by
  by_contra! hs
  obtain ⟨i,hi⟩ := tripleSlot hr hr' he hw hs
  have ha := tripleDot_sep hr hr' he hw hs 2 0 1 (by decide) (by decide) (by decide)
  have hb := tripleDot_union (fun _ : Fin d => z 2) (fun _ => z 0)
    (disjoint_compl_right (a := ({i} : Finset (Fin d))))
  rw [show ({i} : Finset (Fin d)) ∪ {i}ᶜ = univ from sup_compl_eq_top] at hb
  have h := hi 0
  have hc : (along (z 2) (z 0) ^ (d-1))^2 ≤ along (z 2) (z 0)^2 := by
    rw [← sq_abs, abs_pow, ← sq_abs (along (z 2) (z 0))]
    exact pow_le_pow_left₀ (by positivity)
      (show |along (z 2) (z 0)| ^ (d-1) ≤ |along (z 2) (z 0)| by
        simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg _)
          (tripleAlong (z 2) (z 0)) (by omega : 1 ≤ d-1)) 2
  simp only [tripleDot,prod_const,card_compl,card_singleton,card_univ,Fintype.card_fin,pow_one]
    at ha hb h
  linarith [sq_nonneg r]

theorem tripleSym_floor (hd : 2 ≤ d) (hA : 0 < A) (hr : 0 < r) (hr' : r ≤ 1/4)
    (he : tripleSymMin d A ≤ (r^6)^2) :
    2*(1-2*r) ≤ A * tripleSymMin d A := by
  obtain ⟨w,z,hw,h⟩ := tripleSymMin_exists (by omega : 0 < d) hA
  rw [← h] at he ⊢
  let u := fun j (_ : Fin d) => z j
  have hu := tripleSym_mass hd hr hr' (z := z) hw ((tripleCost_norm hA w u hw).trans he)
  have hs := (tripleCorr w u).trans hu.le
  unfold tripleCost
  rw [mul_add,← mul_assoc A,mul_div_cancel₀ _ hA.ne']
  change _ ≤ A * sqF (weightedSum w u) + 2*(3-∑ j, w j * (∏ i, (u j i : ℂ)).re)
  linarith [mul_nonneg hA.le (sqF_nonneg (weightedSum w u))]

theorem tripleSym_trial (hd : 0 < d) (hA : 0 < A) {θ b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hθ : cos (d*θ) = -1) :
    tripleSymMin d A ≤ 1+2*b^2-4*b*cos θ^d+2*b^2*cos (2*θ)^d + 2/A*(2-2*b) := by
  let u := fun j => Circle.exp (![0,θ,-θ] j)
  have hw : ∀ j, |(![1,-b,-b] : Fin 3 → ℝ) j| ≤ 1 := by
    intro j; fin_cases j <;> simp [abs_of_nonneg hb,hb']
  have hc (x : ℝ) : ((Circle.exp x : ℂ)^d).re = cos (d*x) := by
    rw [← Circle.coe_pow,← Circle.exp_natCast_mul,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  refine (tripleSymMin_le hd hA _ u hw).trans_eq ?_
  simp only [tripleCost,tripleNorm,u,tripleExp,prod_const,card_univ,Fintype.card_fin,hc]
  simp [Fin.sum_univ_succ,hθ,← two_mul]
  ring

theorem tripleSym_upper (hd : 0 < d) (hA : 0 < A) :
    tripleSymMin d A ≤ 2*(1-cos (π/d)^d) - (1-cos (2*π/d)^d)/2 + 2/A := by
  have hh : cos (d*(π/d)) = -1 := by rw [mul_div_cancel₀ _ (by positivity),cos_pi]
  refine (tripleSym_trial hd hA (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hh).trans_eq ?_
  rw [← mul_div_assoc]
  ring

theorem tripleSymLinear {A : ℕ → ℝ} (hA : ∀ᶠ d : ℕ in atTop, 0 < A d) (ha : 0 < a)
    (ht : Tendsto (fun d : ℕ => A d / d) atTop (𝓝 a)) :
    Tendsto (fun d : ℕ => (d:ℝ) * tripleSymMin d (A d)) atTop (𝓝 (2/a)) := by
  have hc : Tendsto (fun n : ℕ => (n:ℝ)*(2/A n)) atTop (𝓝 (2/a)) := by
    apply ((tendsto_const_nhds (x := (2:ℝ))).div ht ha.ne').congr'
    filter_upwards with n
    rw [Pi.div_apply, div_div_eq_mul_div]
    ring
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/4)
      (show 0 < (2-b*a)/4 by rw [lt_div_iff₀ ha] at hb; linarith))
    rw [lt_min_iff] at hr'
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (show 0 < (r^6)^2 by positivity)
    filter_upwards [hA,eventually_ge_atTop 2,h.eventually (eventually_gt_atTop b),
      (ht.const_mul b).eventually (gt_mem_nhds (show b*a < 2*(1-2*r) by linarith [hr'.2]))]
      with n hA hn hh h'
    by_contra! hle
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    have he : tripleSymMin n (A n) ≤ (r^6)^2 := le_of_mul_le_mul_left (hle.trans hh.le) hn'
    change b * (A n / n) < _ at h'
    rw [← mul_div_assoc,div_lt_iff₀ hn'] at h'
    linarith only [h',mul_le_mul_of_nonneg_right (tripleSym_floor hn hA hr hr'.1.le he) hn'.le,
      mul_le_mul_of_nonneg_right hle hA.le]
  · intro b hb
    have ht' := (((tripleCos π).const_mul 2).sub ((tripleCos (2*π)).div_const 2)).add hc
    rw [show 2*(π^2/2)-(2*π)^2/2/2+2/a = 2/a by ring] at ht'
    filter_upwards [hA,eventually_gt_atTop 0, ht'.eventually (gt_mem_nhds hb)] with n hA hn he
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (tripleSym_upper hn hA)
      (Nat.cast_nonneg n))
    linarith only [he]

end FlatteningBorderRank.RealExample
