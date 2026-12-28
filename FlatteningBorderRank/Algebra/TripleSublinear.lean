module

public import FlatteningBorderRank.Algebra.TripleCritical

/-! # The leading cost at a sublinear cap -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real Set Filter Topology

variable {x y : ℂ} {L u v t : ℝ}

theorem tripleTriangle_cos (t : ℝ) :
    1-cos t+√3*sin t = 1+2*cos (t-2*π/3) := by
  rw [cos_sub, show 2*π/3 = π-π/3 by ring, cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three]
  ring

def tripleEnvelope (L t : ℝ) : ℝ :=
  min (1-cos t+√3*sin t) (1-cos t+(sin t/t)*L)

theorem tripleEnvelope_max (hL : L < √3*(2*π/3)) :
    ∃ B < (3:ℝ), ∀ t ∈ Icc (π/3) π, tripleEnvelope L t ≤ B := by
  have hc : ContinuousOn (tripleEnvelope L) (Icc (π/3) π) := by
    unfold tripleEnvelope
    have hh : ContinuousOn (fun t => sin t / t) (Icc (π/3) π) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht =>
        (lt_of_lt_of_le (by positivity : 0 < π/3) ht.1).ne')
    fun_prop
  obtain ⟨t,⟨ht,hp⟩,hm⟩ := isCompact_Icc.exists_isMaxOn
    ⟨π,by constructor <;> linarith [pi_pos]⟩ hc
  refine ⟨_,?_,fun _ h => hm h⟩
  unfold tripleEnvelope
  rw [min_lt_iff, tripleTriangle_cos t]
  by_cases he : t = 2*π/3
  · right
    have ht' : 0 < t := by linarith [pi_pos]
    have hs := mul_lt_mul_of_pos_left (show L < √3*t by rwa [he])
      (div_pos (sin_pos_of_pos_of_lt_pi ht' (by linarith [pi_pos])) ht')
    rw [show sin t/t*(√3*t) = √3*sin t by field_simp] at hs
    have h := tripleTriangle_cos t
    rw [show t-2*π/3 = 0 by linarith,cos_zero] at h
    linarith
  left
  have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (show |t-2*π/3| ≤ π by rw [abs_le]; constructor <;> linarith [pi_pos])
    (abs_pos.mpr (sub_ne_zero.mpr he))
  rw [cos_zero,cos_abs] at h
  linarith

theorem tripleNear (hL : L < √3*(2*π/3)) (h₀ : 0 ≤ L) :
    ∃ B < (3:ℝ), ∀ x y, tripleFeasible x y → ∀ u v, tripleV x y u v ≤ L →
      tripleS x y u v ≤ B := by
  obtain ⟨B,hB,h⟩ := tripleEnvelope_max hL
  have hp : 0 < π+1 := by positivity
  have hl : L < π+1 := by
    have hs : √3 < (7:ℝ)/4 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
    nlinarith [pi_lt_d4,pi_pos]
  refine ⟨max B (2+L/(π+1)), max_lt hB (by linarith [(div_lt_one hp).mpr hl]), ?_⟩
  intro a b hf p q hV
  obtain ⟨x,y,u,v,hf,hu,hv,he,hg⟩ := tripleOrder hf p q
  rw [← he] at hV
  rw [← hg]
  let t := (u+v)/2
  have ht : u+v = 2*t := by dsimp [t]; ring
  rcases le_total t (π/3) with h'|h'
  · exact (tripleS_small hf hu hv ht h').trans (le_max_of_le_right
      (le_add_of_nonneg_right (div_nonneg h₀ hp.le)))
  have ht' : 0 < t := by linarith [pi_pos]
  rcases le_or_gt t π with hp'|hp'
  · have hn := sin_nonneg_of_nonneg_of_le_pi ht'.le hp'
    have hh := tripleS_short hf hu hv ht ht' hp'
    refine le_max_of_le_left (le_trans ?_ (h t ⟨h',hp'⟩))
    have hs := hh.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hV
      (div_nonneg hn ht'.le)))
    refine le_min ?_ hs
    rcases le_total t (2*π/3) with hh|hh
    · exact tripleS_steiner hf hu hv ht h' hh
    · have hi : L ≤ √3*t := hL.le.trans (mul_le_mul_of_nonneg_left hh (by positivity))
      apply hs.trans
      rw [show √3*sin t = sin t/t*(√3*t) by field_simp]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (div_nonneg hn ht'.le))
  · have h₁ : |sin t/t| ≤ 1/(π+1) := by
      rw [abs_div,abs_of_pos ht',div_le_div_iff₀ ht' hp]
      have h₂ := abs_sin_sub_sin_le t π
      rw [sin_pi,sub_zero,abs_of_pos (sub_pos.mpr hp')] at h₂
      linarith [mul_le_mul_of_nonneg_left (abs_sin_le_one t) pi_pos.le]
    have h₂ := tripleS_long hf ht ht'
    have h₃ := mul_le_mul h₁ hV (show 0 ≤ tripleV x y (-u) v from norm_nonneg _)
      (by positivity)
    rw [one_div, inv_mul_eq_div] at h₃
    apply le_max_of_le_right
    linarith only [h₂,h₃,mul_nonneg (mul_nonneg hu hv) (sq_nonneg (sin t/t))]

theorem tripleSublinear {A : ℕ → ℝ} (hA : ∀ᶠ n : ℕ in atTop, 0 < A n)
    (ht : Tendsto (fun n : ℕ => A n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ) * tripleMin n (A n)) atTop (𝓝 (4*π^2/3)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨B,hB,hB'⟩ := exists_between (max_lt hb (by positivity))
    rw [max_lt_iff] at hB
    have hL : √B < √3*(2*π/3) := by
      rw [sqrt_lt hB.2.le (by positivity),mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      linarith
    obtain ⟨M,hM,h⟩ := tripleNear hL (sqrt_nonneg _)
    let c := max B (B/(3-M))
    have hc : 0 ≤ c := hB.2.le.trans (le_max_left _ _)
    refine tripleLower_eventually hA hc (le_max_left B _) ?_ ?_ hB.1
    · intro r _
      have h' : Tendsto (fun n : ℕ => A n / n) atTop (𝓝[>] (0:ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
        filter_upwards [hA,eventually_gt_atTop 0] with n hn hn'
        exact div_pos hn (by positivity)
      have h'' := (tendsto_inv_nhdsGT_zero.comp h').const_mul_atTop
        (by norm_num : (0:ℝ) < 2)
      filter_upwards [h''.eventually (eventually_ge_atTop (c-r))] with n hn
      simp only [Function.comp_apply,inv_div] at hn
      exact hn.trans_eq (by ring)
    · intro x y hf u v
      rcases le_total B (tripleV x y u v ^ 2) with h'|h'
      · exact h'.trans (le_add_of_nonneg_right (mul_nonneg hc
          (sub_nonneg.mpr (tripleS_le hf u v))))
      have hs := h x y hf u v (le_sqrt_of_sq_le h')
      have hm : B ≤ c*(3-M) := (div_le_iff₀ (by linarith : 0 < 3-M)).mp (le_max_right _ _)
      linarith only [hm,sq_nonneg (tripleV x y u v), mul_le_mul_of_nonneg_left hs hc]
  · intro b hb
    let t := 2*π/3
    obtain ⟨x,y,hf,hv,hs⟩ := tripleEquilateral t (by dsimp [t]; positivity) le_rfl
    rw [tripleTriangle_cos, show t-2*π/3 = 0 by dsimp [t]; ring,cos_zero] at hs
    have h := tripleSpread_limit x y (-t) t
    rw [hv,show 3*t^2 = 4*π^2/3 by dsimp [t]; ring] at h
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hb))
    filter_upwards [eventually_gt_atTop (N+1),hA] with n hn ha
    cases n with
    | zero => omega
    | succ n =>
      have h₁ := tripleSpread_le (by omega : 0 < n) ha hf (-t) t
      rw [hs,show (3:ℝ) - (1+2*1) = 0 by norm_num,mul_zero,add_zero] at h₁
      rw [Nat.cast_succ]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (by positivity)) (hN n (by omega))

end FlatteningBorderRank.RealExample
