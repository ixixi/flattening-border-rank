module

public import FlatteningBorderRank.Algebra.CapComparison

/-! # Choosing an exact arithmetic center and the positive phase -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {ι : Type*} {l : Filter ι} {A t : ι → ℝ}
  {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}
  {u : ι → Fin d → Circle} {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ}
  {U : Fin d → Circle} {β y : Fin k → ℝ}

/-- The common projective shift which replaces circular centering by
ordinary centering tends to zero in scaled slope coordinates. -/
theorem capRecenter (hk : 2 ≤ k) {Y : ι → Fin k → ℝ}
    (ht : Tendsto t l (𝓝 0)) (hy : Tendsto Y l (𝓝 y)) (hz : ∑ j, y j = 0) :
    ∃ a : ι → ℝ, Tendsto a l (𝓝 0) ∧ ∀ᶠ n in l,
      (∀ j, 0 < 1 + t n^2*a n*Y n j) ∧
      (∑ j, (Y n j - a n) / (1 + t n^2*a n*Y n j)) = 0 := by
  let g n (a : ℝ) := ∑ j, (Y n j - a) / (1 + t n^2*a*Y n j)
  have hg (a : ℝ) : Tendsto (fun n => g n a) l (𝓝 (0 - k*a)) := by
    have hi (j : Fin k) : Tendsto (fun n => (Y n j - a) / (1 + t n^2*a*Y n j))
        l (𝓝 (y j - a)) := by
      simpa using! ((hy.apply_nhds j).sub_const a).div
        ((((ht.pow 2).mul_const a).mul (hy.apply_nhds j)).const_add 1) (by simp)
    simpa only [g, sum_sub_distrib, hz, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      using tendsto_finsetSum univ fun j _ => hi j
  have hp : ∀ᶠ n in l, ∀ a ∈ Set.Icc (-1:ℝ) 1, ∀ j, 0 < 1 + t n^2*a*Y n j := by
    have hh (j : Fin k) : ∀ᶠ n in l, |t n^2 * Y n j| < 1 :=
      (((ht.pow 2).mul (hy.apply_nhds j)).abs).eventually_lt_const (by simp)
    filter_upwards [eventually_all.mpr hh] with n hn a ha j
    have he := (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ha)).trans_lt (hn j)
    rw [← abs_mul, mul_right_comm] at he
    linarith only [(abs_lt.mp he).1]
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have he : ∀ᶠ n in l, ∃ a ∈ Set.Icc (-1:ℝ) 1, g n a = 0 := by
    filter_upwards [hp, (hg (-1)).eventually_const_lt (by simpa using hk' : 0 < 0-(k:ℝ)*(-1)),
      (hg 1).eventually_lt_const (by simpa using hk' : 0-(k:ℝ)*1 < 0)] with n hn h1 h2
    have hc : ContinuousOn (g n) (Set.Icc (-1:ℝ) 1) := by
      unfold g
      apply continuousOn_finsetSum
      intro j _
      exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun a ha => (hn a ha j).ne')
    exact intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) hc ⟨h2.le,h1.le⟩
  obtain ⟨S,hS,hs⟩ := he.exists_mem
  choose! a ha he' using hs
  have ha' : ∀ᶠ n in l, a n ∈ Set.Icc (-1:ℝ) 1 := (show ∀ᶠ n in l, n ∈ S from hS).mono ha
  have he'' : ∀ᶠ n in l, g n (a n) = 0 := (show ∀ᶠ n in l, n ∈ S from hS).mono he'
  refine ⟨a,?_,(hp.and (ha'.and he'')).mono fun n hn => ⟨hn.1 _ hn.2.1,hn.2.2⟩⟩
  have hta : Tendsto (fun n => t n ^ 2 * a n) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (show Tendsto (fun n => t n^2) l (𝓝 0) by simpa using ht.pow 2)
    filter_upwards [ha'] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (abs_le.mpr hn)
  let D n j := 1 + t n^2 * a n * Y n j
  have hD (j) : Tendsto (fun n => D n j) l (𝓝 1) := by
    simpa using! (hta.mul (hy.apply_nhds j)).const_add 1
  have h1 : Tendsto (fun n => ∑ j, Y n j / D n j) l (𝓝 0) := by
    simpa only [div_one, hz, Pi.div_apply] using tendsto_finsetSum univ
      fun j _ => (hy.apply_nhds j).div (hD j) one_ne_zero
  have h2 : Tendsto (fun n => ∑ j, 1 / D n j) l (𝓝 (k : ℝ)) := by
    simpa using tendsto_finsetSum univ fun j _ => (hD j).inv₀ one_ne_zero
  have hh := h1.div h2 hk'.ne'
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [h2.eventually_ne hk'.ne',he''] with n hn h
  rw [Pi.div_apply, div_eq_iff hn, ← sub_eq_zero, mul_sum, ← sum_sub_distrib]
  simpa only [g, D, sub_div, mul_one_div] using h

/-- The unit ray in the frame of 1. -/
def capRay (x : ℝ) : Circle := (capDirection 1 x).choose

theorem capRay_coe (x : ℝ) : (capRay x : ℂ) =
    (1 + (x : ℂ) * Complex.I) / ↑(Real.sqrt (1+x^2)) := by
  have h : Real.sqrt (1+x^2) * (capRay x : ℂ).re = 1 ∧
      Real.sqrt (1+x^2) * (capRay x : ℂ).im = x := by
    simpa [capRay, along, across, dir] using (capDirection 1 x).choose_spec
  have hp : 0 < Real.sqrt (1+x^2) := by positivity
  apply Complex.ext
  · simp [Complex.div_ofReal_re]
    rw [← one_div]
    exact (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans h.1)
  · simp [Complex.div_ofReal_im]
    exact (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans h.2)

theorem capRay_zero : capRay 0 = 1 := by
  rw [← Circle.coe_inj, capRay_coe]
  simp

theorem capRay_continuous : Continuous capRay := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x => (capRay x : ℂ))
  simp only [capRay_coe]
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  exact fun x => Complex.ofReal_ne_zero.mpr (by positivity)

theorem capOrient {σ : ℝ} (hd : 0 < d) (hs : |σ| = 1) :
    ∃ (q : Fin d → Circle) (ε : Fin d → ℝ), (∀ i, (q i : ℂ) = ε i) ∧ (∏ i, ε i) = σ := by
  let i : Fin d := ⟨0,hd⟩
  let ε j := if j = i then σ else 1
  have hε (j) : ‖(ε j : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold ε
    split <;> simp [hs]
  exact ⟨fun j => ⟨ε j, mem_sphere_zero_iff_norm.mpr (hε j)⟩, ε, fun _ => rfl, by simp [ε]⟩

theorem capOrient_phase {σ : ℝ} (hs : |σ| = 1) {q : Fin d → Circle} {ε : Fin d → ℝ}
    (hq : ∀ i, (q i : ℂ) = ε i) (he : (∏ i, ε i) = σ) (U : Fin d → Circle)
    (hσ : gapPhase c U (k-1) = σ) :
    gapPhase c (fun i => q i * U i) (k-1) = 1 := by
  have h : σ ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  rw [← h, sq, ← hσ]
  conv_rhs => lhs; rw [hσ]
  simp only [gapPhase, Circle.coe_mul, hq, prod_mul_distrib, ← Complex.ofReal_prod, he,
    mul_left_comm c, mul_assoc (σ : ℂ), Complex.re_ofReal_mul, mul_div_assoc]

theorem capOrient_rotation {q u v : Circle} {ε t a x : ℝ} (hq : (q : ℂ) = ε)
    (hx : across u v = along u v * (t*x)) (hp : 0 < 1+t^2*a*x) :
    let z := q * u * capRay (t*a)
    along z v = ε * along u v * ((1 + t^2*a*x) / Real.sqrt (1+(t*a)^2)) ∧
      across z v = along z v * (t*((x-a)/(1+t^2*a*x))) := by
  let z := q * u * capRay (t*a)
  let R := Real.sqrt (1+(t*a)^2)
  have hr : 0 < R := by unfold R; positivity
  have he : R * along z v = ε * (along u v + t*a * across u v) ∧
      R * across z v = ε * (across u v - t*a * along u v) := by
    simp [along, across, dir, z, capRay_coe, hq, Complex.mul_re, Complex.mul_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im]
    unfold R at *
    constructor <;> field_simp <;> ring
  rw [hx] at he
  have hs : along z v = ε * along u v * ((1+t^2*a*x) / R) := by
    apply mul_left_cancel₀ hr.ne'
    rw [he.1]
    field_simp
  refine ⟨hs,?_⟩
  apply mul_left_cancel₀ hr.ne'
  change R * across z v = R * (along z v * _)
  rw [he.2, ← mul_assoc R, he.1, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff hp.ne']
  ring

theorem capAligned_of_slopes {A t : ℝ} (hc : c ≠ 0) (hA : 0 < A)
    (htA : t^(k-1) = A⁻¹) {w : Fin k → ℝ} {v : Fin k → Fin d → Circle}
    {e : Equiv.Perm (Fin k)} {u : Fin d → Circle} {b x : Fin k → ℝ}
    (hw : ∀ j, |w j| ≤ A * ‖c‖) (hx : ∑ j, x j = 0)
    (h : CapSlopes c A t (w ∘ e) (v ∘ e) u b (fun j _ => x j)) :
    CapAligned c A t w v e u b x := by
  have hn := mul_pos hA (norm_pos_iff.mpr hc)
  have hr (j : Fin k) : |w (e j)| / (A * ‖c‖) =
      |b j| * Real.sqrt (1+(t*x j)^2)^d := by
    simpa only [prod_const, card_univ, Fintype.card_fin, Function.comp_apply] using h.ratio hA hc j
  refine ⟨hx,h.slope,h.weight,fun j => ?_,fun j => ?_,fun S => ?_⟩
  · rw [← hr, mul_div_cancel₀ _ hn.ne']
  · have hle := (div_le_one hn).mpr (hw (e j))
    have he := pow_le_pow_left₀ (by positivity) hle 2
    rw [hr, mul_pow, sq_abs, ← pow_mul, mul_comm d, pow_mul, Real.sq_sqrt (by positivity),
      mul_pow, one_pow] at he
    exact he
  · have he : weightedSum (w ∘ e) (v ∘ e) = weightedSum w v := by
      funext a
      exact Equiv.sum_comp e (fun j => w j * ∏ i, dir (v j i) (a i))
    rw [← he, h.coord htA]
    simp only [mixedMoment, prod_const]

end FlatteningBorderRank.RealExample
end
end
