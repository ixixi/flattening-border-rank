module

public import FlatteningBorderRank.Algebra.TripleMean

/-! # Gram inequalities for three binary powers -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d : ℕ}

theorem tripleGram (u v w : Circle) :
    along u v ^ 2 + along u w ^ 2 + along v w ^ 2 =
      1 + 2*along u v*along u w*along v w := by
  have hh : along u v*along u w + across u v*across u w = along v w := by
    unfold along across
    linear_combination (dir v 0 * dir w 0 + dir v 1 * dir w 1) * dir_unit u
  rw [← hh]
  linear_combination (1 - along u w ^ 2) * along_across_sq u v +
    across u v ^ 2 * along_across_sq u w

theorem tripleAlong (u v : Circle) : |along u v| ≤ 1 := by
  nlinarith [sq_abs (along u v),along_across_sq u v,sq_nonneg (across u v)]

theorem tripleGram_lower (hd : 2 ≤ d) {a b c : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hg : a^2+b^2+c^2 = 1+2*a*b*c) :
    tripleM d ≤ 3 + 2*(-|a|^d - |b|^d + |c|^d) := by
  let x := arccos |a|
  let y := arccos |b|
  have e₁ : cos x = |a| := cos_arccos (by linarith [abs_nonneg a]) ha
  have e₂ : cos y = |b| := cos_arccos (by linarith [abs_nonneg b]) hb
  have hx : 0 ≤ x := arccos_nonneg _
  have hy : 0 ≤ y := arccos_nonneg _
  have hp : x ≤ π/2 := arccos_le_pi_div_two.mpr (abs_nonneg _)
  have hq : y ≤ π/2 := arccos_le_pi_div_two.mpr (abs_nonneg _)
  rcases le_total (π/2) (x+y) with h|h
  · have hl : |b| ≤ sin x := by
      rw [← e₂, ← cos_pi_div_two_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have h₁ := pow_le_pow_of_le_one (abs_nonneg a) ha hd
    have h₂ := pow_le_pow_of_le_one (abs_nonneg b) hb hd
    have h₃ := sin_sq_add_cos_sq x
    rw [e₁] at h₃
    linarith [tripleM_one d,pow_le_pow_left₀ (abs_nonneg b) hl 2,pow_nonneg (abs_nonneg c) d]
  obtain ⟨t,ht,hle⟩ := tripleF_diagonal hd hx hy h
  have hsin : 0 ≤ sin x * sin y := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hx (by linarith))
    (sin_nonneg_of_nonneg_of_le_pi hy (by linarith))
  have hsq : (sin x * sin y)^2 = (a*b-c)^2 := by
    rw [mul_pow, sin_sq, sin_sq, e₁, e₂, sq_abs, sq_abs]
    linear_combination -hg
  have hle' : cos (x+y) ≤ |c| := by
    rw [cos_add,e₁,e₂,← abs_mul]
    have ht' := abs_sub_abs_le_abs_sub (a*b) c
    rw [show |a*b-c| = sin x * sin y by rw [← sqrt_sq_eq_abs, ← hsq,sqrt_sq hsin]] at ht'
    linarith
  have hh := pow_le_pow_left₀ (cos_nonneg_of_mem_Icc ⟨by linarith,h⟩) hle' d
  have hm := (tripleM_diag d t ht).trans hle
  unfold tripleF at hm
  rw [e₁,e₂] at hm
  linarith

theorem tripleGram_signed (hd : 2 ≤ d) {a b c p q r : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hg : a^2+b^2+c^2 = 1+2*a*b*c)
    (hp : |p| = |a|^d) (hq : |q| = |b|^d) (hr : |r| = |c|^d)
    (hs : p*q*r = (a*b*c)^d) : tripleM d ≤ 3 + 2*(p+q+r) := by
  have hp' := neg_abs_le p
  have hq' := neg_abs_le q
  have hr' := neg_abs_le r
  rw [hp] at hp'
  rw [hq] at hq'
  rw [hr] at hr'
  rcases le_or_gt 0 r with h|h
  · rw [abs_of_nonneg h] at hr
    linarith [tripleGram_lower hd ha hb hg]
  rcases le_or_gt 0 q with h'|h'
  · rw [abs_of_nonneg h'] at hq
    linarith [tripleGram_lower hd ha hc (b := c) (c := b) (by linarith)]
  rcases le_or_gt 0 p with h''|h''
  · rw [abs_of_nonneg h''] at hp
    linarith [tripleGram_lower hd hb hc (c := a) (by linarith)]
  have ht : a*b*c < 0 := by
    by_contra! hn
    linarith [pow_nonneg hn d, mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h'' h') h]
  have hle (x : ℝ) (hx : |x| ≤ 1) : |x|^d ≤ x^2 := by
    simpa only [sq_abs] using pow_le_pow_of_le_one (abs_nonneg x) hx hd
  linarith [hle a ha,hle b hb,hle c hc,tripleM_one d]

theorem tripleNorm_signed (hd : 2 ≤ d) (w : Fin 3 → ℝ) (z : Fin 3 → Circle)
    (hw : ∀ j, |w j| = 1) :
    tripleM d ≤ sqF (weightedSum w (fun j (_ : Fin d) => z j)) := by
  have hs (j) : w j ^ 2 = 1 := by rw [← sq_abs, hw, one_pow]
  rw [tripleNorm]
  simp only [prod_const,card_univ,Fintype.card_fin,hs]
  norm_num
  apply tripleGram_signed hd (tripleAlong (z 0) (z 1)) (tripleAlong (z 0) (z 2))
    (tripleAlong (z 1) (z 2)) (tripleGram _ _ _)
  · simp [abs_mul,abs_pow,hw]
  · simp [abs_mul,abs_pow,hw]
  · simp [abs_mul,abs_pow,hw]
  · rw [mul_pow,mul_pow]
    generalize along (z 0) (z 1)^d = a
    generalize along (z 0) (z 2)^d = b
    generalize along (z 1) (z 2)^d = c
    calc _ = w 0 ^2 * w 1 ^2 * w 2 ^2 * (a*b*c) := by ring
         _ = _ := by simp [hs]

end FlatteningBorderRank.RealExample
