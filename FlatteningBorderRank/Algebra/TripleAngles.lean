module

public import FlatteningBorderRank.Algebra.TripleCost
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Three signed powers: the two-angle minimum lies on the diagonal -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d : ℕ} {x y z : ℝ}

def tripleG (d : ℕ) (x : ℝ) := sin x * cos x ^ (d - 1)

theorem tripleG_deriv (hd : 2 ≤ d) (x : ℝ) :
    HasDerivAt (tripleG d) (cos x ^ (d-2) * (1 - d * sin x ^ 2)) x := by
  convert (hasDerivAt_sin x).mul ((hasDerivAt_cos x).pow (d-1)) using 1
  · rfl
  simp only [Pi.pow_apply]
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, show d-1-1 = d-2 by omega,
    show cos x ^ (d-1) = cos x ^ (d-2) * cos x by
      rw [← pow_succ, show d-2+1 = d-1 by omega]]
  linear_combination -cos x ^ (d-2) * sin_sq_add_cos_sq x

theorem tripleG_two (hd : 2 ≤ d) (hx : 0 ≤ x) (hy : x < y) (hz : y < z)
    (hp : z ≤ π/2) (h₁ : tripleG d x = tripleG d y) (h₂ : tripleG d y = tripleG d z) :
    False := by
  have hc : Continuous (tripleG d) := by unfold tripleG; fun_prop
  obtain ⟨a,⟨ha,ha'⟩,ha₀⟩ := exists_hasDerivAt_eq_zero hy hc.continuousOn h₁
    (fun x _ => tripleG_deriv hd x)
  obtain ⟨b,⟨hb,hb'⟩,hb₀⟩ := exists_hasDerivAt_eq_zero hz hc.continuousOn h₂
    (fun x _ => tripleG_deriv hd x)
  have h (t : ℝ) (ht : 0 < t) (hp' : t < π/2) :
      0 < cos t ^ (d-2) := pow_pos (cos_pos_of_mem_Ioo ⟨by linarith, hp'⟩) _
  have ha₁ := (mul_eq_zero.mp ha₀).resolve_left (h a (by linarith) (by linarith)).ne'
  have hb₁ := (mul_eq_zero.mp hb₀).resolve_left (h b (by linarith) (by linarith)).ne'
  have hlt : sin a < sin b :=
    strictMonoOn_sin ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  have hsa := sin_pos_of_pos_of_lt_pi (show 0 < a by linarith) (by linarith)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  linarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hsa.le (by decide : 2 ≠ 0)) hd']

def tripleF (d : ℕ) (x y : ℝ) := 3 - 2*cos x ^ d - 2*cos y ^ d + 2*cos (x+y) ^ d

theorem tripleF_stationary (hd : 2 ≤ d) (hx : 0 < x) (hp : x+y < π/2)
    (hm : ∀ t ∈ Set.Icc 0 (π/2-y), tripleF d x y ≤ tripleF d t y) :
    tripleG d x = tripleG d (x+y) := by
  have h : IsLocalMin (fun t => tripleF d t y) x :=
    IsMinOn.isLocalMin (fun t ht => hm t ht) (Icc_mem_nhds hx (by linarith))
  have h₁ := (((hasDerivAt_cos x).pow d).const_mul 2).const_sub 3
  have h₂ := (((hasDerivAt_id' x).add_const y).cos.pow d).const_mul 2
  have he := h.hasDerivAt_eq_zero ((h₁.sub_const (2*cos y ^ d)).add h₂)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  apply mul_left_cancel₀ hd'.ne'
  unfold tripleG
  linarith

theorem tripleF_boundary (hd : 2 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : x+y = π/2) :
    1 ≤ tripleF d x y := by
  have h (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ π/2) :
      cos t ^ d ≤ cos t ^ 2 :=
    pow_le_pow_of_le_one (cos_nonneg_of_mem_Icc ⟨by linarith,ht'⟩) (cos_le_one t) hd
  have h₁ := h x hx (by linarith)
  have h₂ := h y hy (by linarith)
  have he : cos y = sin x := by rw [show y = π/2-x by linarith, cos_pi_div_two_sub]
  unfold tripleF
  rw [hp, cos_pi_div_two, zero_pow (by omega : d ≠ 0)]
  rw [he] at h₂ ⊢
  linarith [sin_sq_add_cos_sq x]

theorem tripleF_diagonal (hd : 2 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : x+y ≤ π/2) :
    ∃ t ∈ Set.Icc (0:ℝ) (π/4), tripleF d t t ≤ tripleF d x y := by
  let K := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ π/2}
  have hc : IsCompact K := by
    apply (isCompact_Icc (a := ((0,0) : ℝ × ℝ)) (b := (π/2,π/2))).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro ⟨a,b⟩ ⟨ha,hb,he⟩
      exact ⟨⟨ha,hb⟩, ⟨show a ≤ π/2 by dsimp at *; linarith,
        show b ≤ π/2 by dsimp at *; linarith⟩⟩
  have hf : Continuous (fun p : ℝ × ℝ => tripleF d p.1 p.2) := by unfold tripleF; fun_prop
  obtain ⟨⟨a,b⟩,⟨ha,hb,he⟩,hm⟩ := hc.exists_isMinOn ⟨(x,y),hx,hy,hp⟩ hf.continuousOn
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  change a + b ≤ π/2 at he
  have hle : tripleF d a b ≤ tripleF d x y := hm (a := (x,y)) ⟨hx,hy,hp⟩
  by_cases h : 1 ≤ tripleF d a b
  · exact ⟨0,⟨le_rfl,by positivity⟩,by rw [show tripleF d 0 0 = 1 by norm_num [tripleF]]; exact h.trans hle⟩
  have ha' : 0 < a := ha.lt_of_ne (by rintro rfl; simp [tripleF] at h; linarith)
  have hb' : 0 < b := hb.lt_of_ne (by rintro rfl; simp [tripleF] at h; linarith)
  have he' := he.lt_of_ne (fun h' => h (tripleF_boundary hd ha hb h'))
  have h₁ := tripleF_stationary hd ha' he' (fun t ht => hm (a := (t,b))
    ⟨ht.1,hb,show t+b ≤ π/2 by linarith [ht.2]⟩)
  have hc' (t u) : tripleF d u t = tripleF d t u := by unfold tripleF; rw [add_comm u]; ring
  have h₂ : tripleG d b = tripleG d (a+b) := by
    rw [add_comm]
    apply tripleF_stationary hd hb' (by linarith)
    intro t ht
    rw [hc' a b, hc' a t]
    exact hm (a := (a,t)) ⟨ha,ht.1,show a+t ≤ π/2 by linarith [ht.2]⟩
  rcases lt_trichotomy a b with hlt|rfl|hlt
  · exact (tripleG_two hd ha hlt (by linarith) he (h₁.trans h₂.symm) h₂).elim
  · exact ⟨a,⟨ha,by linarith⟩,hle⟩
  · exact (tripleG_two hd hb hlt (by linarith) he (h₂.trans h₁.symm) h₁).elim

end FlatteningBorderRank.RealExample
