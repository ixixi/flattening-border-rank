module

public import FlatteningBorderRank.Algebra.TripleMean

/-! # A uniform estimate for the three-power minimum -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d : ℕ}

/-- Positive cube root of one half. -/
def tripleBeta := exp (-log 2/3)

def tripleInfinity := 3-3*tripleBeta

theorem tripleBeta_cube : tripleBeta^3 = 1/2 := by
  unfold tripleBeta
  rw [← exp_natCast_mul, show (↑(3:ℕ) : ℝ)*(-log 2/3) = -log 2 by norm_num; ring,
    exp_neg,exp_log (by norm_num),one_div]

theorem tripleInfinity_bound : 0 < tripleInfinity ∧ tripleInfinity < 16/25 := by
  have h : 0 < tripleBeta := exp_pos _
  unfold tripleInfinity
  constructor
  · have he : tripleBeta < 1 := by
      by_contra! hn
      have := pow_le_pow_left₀ zero_le_one hn 3
      linarith [tripleBeta_cube]
    linarith
  · have he : 79/100 < tripleBeta := by
      by_contra! hn
      linarith [pow_le_pow_left₀ h.le hn 3,tripleBeta_cube]
    linarith

theorem tripleQuartic (x : ℝ) : tripleInfinity ≤ 3-4*x+2*x^4 := by
  have h := mul_nonneg (sq_nonneg (x-tripleBeta))
    (add_nonneg (sq_nonneg (x+tripleBeta)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (sq_nonneg tripleBeta)))
  unfold tripleInfinity
  linear_combination 2*h + (6*tripleBeta - 8*x)*tripleBeta_cube

theorem tripleMean_error {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) (hd : 0 < d) :
    (((1+h)/2)^d)^2 - h^d ≤ 1/(d:ℝ) := by
  obtain ⟨ha,hb⟩ := hh
  let q := (1+h)/2
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := by unfold q; linarith
  have he : q^2-h = (1-q)^2 := by unfold q; ring
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ : d * (1-q) * q^(d-1) ≤ 1 := by
    have h : (0:ℝ) ≤ (1-q)/q := div_nonneg (by linarith) hq.le
    have ht := one_add_mul_le_pow (show -2 ≤ (1-q)/q by linarith) d
    have hh := mul_le_mul_of_nonneg_right ht (pow_nonneg hq.le d)
    rw [← mul_pow,show (1+(1-q)/q)*q = 1 by field_simp; ring,one_pow] at hh
    have hq₁ : q^d = q^(d-1)*q := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hq₁] at hh
    have hle : d * (1-q) * q^(d-1) ≤ (1+d*((1-q)/q))*(q^(d-1)*q) := by
      field_simp
      nlinarith [mul_nonneg (pow_nonneg hq.le (d-1)) hq.le]
    exact hle.trans hh
  have ht := (le_abs_self _).trans (abs_pow_sub_pow_le (q^2) h d)
  rw [abs_of_nonneg (sq_nonneg q),abs_of_nonneg ha,max_eq_left (by linarith [sq_nonneg (1-q)]),
    he,abs_of_nonneg (sq_nonneg _),← pow_mul,mul_comm 2 d,pow_mul] at ht
  change (q ^ d)^2 - _ ≤ _
  refine ht.trans ?_
  rw [le_div_iff₀ hd']
  have hn : 0 ≤ d * (1-q) * q^(d-1) :=
    mul_nonneg (mul_nonneg hd'.le (by linarith)) (by positivity)
  rw [← pow_mul,mul_comm 2 (d-1),pow_mul]
  nlinarith only [pow_le_pow_left₀ hn h₁ 2]

theorem tripleM_close (hd : 0 < d) :
    tripleInfinity - 2/(d:ℝ) ≤ tripleM d ∧ tripleM d ≤ tripleInfinity := by
  constructor
  · obtain ⟨h,hh,he⟩ := (tripleM_min d).1
    let x := √(((1+h)/2)^d)
    have hp : x^4 = (((1+h)/2)^d)^2 := by
      have ha := hh.1
      unfold x
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (by positivity)]
    rw [← he,tripleR]
    change _ ≤ 3 - 4*x+2*h^d
    have h₁ := tripleMean_error hh hd
    rw [← hp] at h₁
    rw [show 2/(d:ℝ) = 2*(1/d) by ring]
    linarith [tripleQuartic x]
  · let h := exp (4*(-log 2/3)/d)
    have hh : 0 < h := exp_pos _
    have hu : h ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by linarith [log_pos (by norm_num : (1:ℝ) < 2)]) (by positivity))
    have hb : h^d = tripleBeta^4 := by
      unfold h tripleBeta
      rw [← exp_natCast_mul,← exp_natCast_mul,mul_div_cancel₀ _ (by positivity),Nat.cast_ofNat]
    have hq : 0 ≤ (1+h)/2 := by positivity
    have hs : tripleBeta ≤ √(((1+h)/2)^d) := by
      apply le_sqrt_of_sq_le
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [← pow_mul,show (2:ℕ)*2=4 by decide, ← hb,← pow_mul,mul_comm d 2,pow_mul]
      exact pow_le_pow_left₀ hh.le (by nlinarith [sq_nonneg (h-1)]) _
    apply ((tripleM_min d).2 ⟨h,⟨hh.le,hu⟩,rfl⟩).trans
    rw [tripleR,hb,show tripleBeta^4 = tripleBeta^3*tripleBeta by ring,tripleBeta_cube,
      tripleInfinity]
    linarith

theorem tripleM_limit : Tendsto tripleM atTop (𝓝 tripleInfinity) := by
  have hl := (tendsto_const_nhds (x := tripleInfinity)).sub
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun _ hd => (tripleM_close hd).1)
    ((eventually_gt_atTop 0).mono fun _ hd => (tripleM_close hd).2)

end FlatteningBorderRank.RealExample
