module

public import FlatteningBorderRank.Algebra.GapBasic
public import FlatteningBorderRank.Algebra.GapNodes

/-! # Symmetric samples and the coefficient cap

The weights below are multiplied by the (k−1)-st power of the step, so
that even the zero-step values are defined by polynomials. The missing
linear term leaves enough slack to normalize every factor.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology Finset

variable {d k : ℕ} {c : ℂ} {y : Fin k → ℝ} {f : ℕ → ℝ} {h : ℝ}

/-- Lagrange weights multiplied by the common power of the step. -/
def scaledWeight (y : Fin k → ℝ) (f : ℕ → ℝ) (h : ℝ) (j : Fin k) : ℝ :=
  ∑ r ∈ range k, f r * (Lagrange.basis univ y j).coeff r * h ^ (k-1-r)

def sampleRest (y : Fin k → ℝ) (f : ℕ → ℝ) (h : ℝ) (j : Fin k) : ℝ :=
  ∑ r ∈ range (k-2), f r * (Lagrange.basis univ y j).coeff r * h ^ (k-3-r)

theorem scaledWeight_split (hk : 2 ≤ k) (hi : Function.Injective y)
    (hf : f (k-2) = 0) (h : ℝ) (j : Fin k) :
    scaledWeight y f h j = f (k-1) * (nodeDen y j)⁻¹ + h ^ 2 * sampleRest y f h j := by
  unfold scaledWeight sampleRest
  rw [show range k = range ((k-1)+1) by rw [Nat.sub_add_cancel (by omega)],
    sum_range_succ, nodeBasis_top hi, Nat.sub_self, pow_zero, mul_one,
    show range (k-1) = range ((k-2)+1) by rw [show k-2+1 = k-1 by omega],
    sum_range_succ, hf, zero_mul, zero_mul, add_zero, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have hh := mem_range.mp hr
  rw [show k-1-r = 2+(k-3-r) by omega, pow_add]
  ring

/-- A signed sum of powers before normalizing the factors. -/
def samplePower (d : ℕ) (c : ℂ) (z : Circle) (y : Fin k → ℝ) (f : ℕ → ℝ) (h : ℝ) :
    Arr ℝ (format d) :=
  fun a => ∑ j, ‖c‖ * (scaledWeight y f h j / h ^ (k-1)) *
    curve (fun _ => (z : ℂ)) (h * y j) a

def sampleValue (y : Fin k → ℝ) (f : ℕ → ℝ) (h : ℝ) (m : ℕ) : ℝ :=
  ∑ j, scaledWeight y f h j / h ^ (k-1) * (h * y j) ^ m

theorem sampleCoord (hc : c ≠ 0) (z : Circle) (y : Fin k → ℝ) (f : ℕ → ℝ)
    (h : ℝ) (S : Finset (Fin d)) :
    gapCoord c (fun _ => z) (samplePower d c z y f h) S = sampleValue y f h S.card := by
  rw [gapCoord, div_eq_iff (norm_ne_zero_iff.mpr hc), sampleValue, sum_mul]
  simp only [rot, samplePower, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← gapWord_weight S,
    ← rot_curve (u := fun _ : Fin d => (z : ℂ)) (fun _ => Circle.norm_coe z)]
  simp only [rot, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem sampleValue_low (hi : Function.Injective y) (f : ℕ → ℝ) (hh : h ≠ 0)
    {m : ℕ} (hm : m < k) : sampleValue y f h m = f m := by
  simp only [sampleValue, scaledWeight, sum_div, sum_mul]
  rw [sum_comm]
  have hr (r : ℕ) :
      (∑ j, f r * (Lagrange.basis univ y j).coeff r * h ^ (k-1-r) / h ^ (k-1) *
        (h * y j) ^ m) = if m = r then f m else 0 := by
    calc
      _ = f r * h ^ (k-1-r) * h ^ m / h ^ (k-1) *
            ∑ j, (Lagrange.basis univ y j).coeff r * y j ^ m := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
      _ = _ := by
        rw [nodeBasis_exact hi hm]
        split
        · subst r
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega),
            mul_div_cancel_right₀ _ (pow_ne_zero _ hh), mul_one]
        · rw [mul_zero]
  simp [hr, hm]

/-- The unit direction along the vector (1,x) in the frame of z. -/
theorem sample_direction (z : Circle) (x : ℝ) :
    ∃ w : Circle, ∀ i, frame z 0 i + x * frame z 1 i = Real.sqrt (1 + x^2) * dir w i := by
  let b := fun i => frame z 0 i + x * frame z 1 i
  have hs : 0 < Real.sqrt (1 + x^2) := by positivity
  have hn : ‖scalar b‖ = Real.sqrt (1+x^2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
    rw [Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq]
    have z1 := Circle.normSq_coe z
    rw [Complex.normSq_apply] at z1
    simp [Complex.normSq_apply, scalar, b, frame]
    linear_combination (1+x^2) * z1
  let w : Circle := ⟨scalar b / ↑(Real.sqrt (1+x^2)), mem_sphere_zero_iff_norm.mpr
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, hn, div_self hs.ne'])⟩
  refine ⟨w, fun i => ?_⟩
  change b i = _
  fin_cases i <;> simp [dir, w, Complex.div_ofReal_re, Complex.div_ofReal_im, scalar,
    mul_div_cancel₀ _ hs.ne']

theorem samplePower_cap (d : ℕ) (c : ℂ) (z : Circle) {A : ℝ} (hA : 0 ≤ A)
    (hcap : ∀ j, |scaledWeight y f h j / h ^ (k-1) * Real.sqrt (1+(h*y j)^2) ^ d| ≤ A) :
    symGap d k c A ≤ gapError c k (samplePower d c z y f h) := by
  choose w hw using fun j => sample_direction z (h * y j)
  let b := fun j => scaledWeight y f h j / h ^ (k-1) * Real.sqrt (1+(h*y j)^2) ^ d
  refine (symGap_min d k c hA).2 ⟨fun j => b j * ‖c‖, w, ?_, ?_⟩
  · intro j
    rw [abs_mul, abs_of_nonneg (norm_nonneg c)]
    exact mul_le_mul_of_nonneg_right (hcap j) (norm_nonneg _)
  · congr 1
    funext a
    refine sum_congr rfl fun j _ => ?_
    simp only [curve, hw, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, b]
    ring

def sampleStep (t : ℝ) : ℝ := t * (1+t)

theorem sampleStep_pos {t : ℝ} (ht : 0 < t) : 0 < sampleStep t := by
  unfold sampleStep
  positivity

theorem sampleStep_tendsto (hk : 2 ≤ k) :
    Tendsto (fun A => sampleStep (gapScale k A)) atTop (𝓝 0) := by
  simpa only [sampleStep, zero_mul] using
    (gapScale_tendsto hk).mul ((gapScale_tendsto hk).const_add 1)

/-- The square of the normalized coefficient, scaled by the step to
the power 2(k−1), has a continuous quadratic remainder. -/
theorem scaledWeight_square (hk : 2 ≤ k) (hi : Function.Injective y)
    (hf : f (k-2) = 0) (j : Fin k) (d : ℕ) :
    ∃ p : ℝ → ℝ, Continuous p ∧ ∀ h : ℝ,
    (scaledWeight y f h j * Real.sqrt (1+(h*y j)^2) ^ d) ^ 2 =
      (f (k-1) * (nodeDen y j)⁻¹)^2 + h^2 * p h := by
  let L := f (k-1) * (nodeDen y j)⁻¹
  let q (h : ℝ) := sampleRest y f h j
  let r (h : ℝ) := ∑ i ∈ range d, ((h*y j)^2+1)^i
  refine ⟨fun h => 2*L*q h + h^2 * (q h)^2 + (L+h^2*q h)^2 * r h * y j ^ 2,
    by unfold r q sampleRest; fun_prop, ?_⟩
  intro h
  rw [scaledWeight_split hk hi hf, mul_pow, ← pow_mul, mul_comm d, pow_mul,
    Real.sq_sqrt (by positivity), add_comm 1, ← geom_sum_mul_add]
  change (L+h^2*q h)^2 * (r h * (h*y j)^2 + 1) = L^2 + _
  ring

/-- The slack t in h/t = 1+t dominates the quadratic correction. -/
theorem scaledWeight_cap (hk : 2 ≤ k) (hy : ∀ j, 1 ≤ |nodeDen y j|)
    (hf : f (k-2) = 0) (hs : f (k-1)^2 = 1) (d : ℕ) :
    ∀ᶠ A in atTop, ∀ j, let h := sampleStep (gapScale k A)
      |scaledWeight y f h j / h ^ (k-1) * Real.sqrt (1+(h*y j)^2) ^ d| ≤ A := by
  rw [eventually_all]
  intro j
  obtain ⟨p, hp, he⟩ := scaledWeight_square hk (node_injective hy) hf j d
  have hl : (f (k-1) * (nodeDen y j)⁻¹)^2 ≤ 1 := by
    rw [mul_pow, hs, one_mul, inv_pow, ← sq_abs]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (hy j))
  have ht := gapScale_tendsto hk
  have ht' := (ht.mul ((ht.const_add 1).pow 2)).mul
    ((hp.tendsto 0).comp (sampleStep_tendsto hk))
  simp only [zero_mul, Function.comp_def] at ht'
  filter_upwards [eventually_gt_atTop 0, ht'.eventually_lt_const zero_lt_one] with A hA hsmall
  let t := gapScale k A
  have ht0 : 0 < t := gapScale_pos k hA
  have hh : 0 < sampleStep t := sampleStep_pos ht0
  have ha : A * sampleStep t ^ (k-1) = (1+t) ^ (k-1) := by
    rw [sampleStep, mul_pow, ← mul_assoc, show t = _ from rfl,
      gapScale_pow hk hA, mul_inv_cancel₀ hA.ne', one_mul]
  dsimp only
  rw [div_mul_eq_mul_div, abs_div, abs_of_pos (pow_pos hh _), div_le_iff₀ (pow_pos hh _), ha]
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [he, ← pow_mul]
  have hlt : (sampleStep t)^2 * p (sampleStep t) ≤ t := by
    have ht1 : t * (1+t)^2 * p (sampleStep t) < 1 := hsmall
    unfold sampleStep at *
    nlinarith only [mul_lt_mul_of_pos_left ht1 ht0]
  calc
    _ ≤ 1+t := add_le_add hl hlt
    _ = (1+t)^1 := by rw [pow_one]
    _ ≤ (1+t)^((k-1)*2) := pow_le_pow_right₀ (by linarith) (by omega)

/-- At and above weight k we can factor out a positive power of the step. -/
theorem sampleValue_high (hk : 2 ≤ k) (hi : Function.Injective y)
    (hf : f (k-2) = 0) (hh : h ≠ 0) {m : ℕ} (hm : k ≤ m) :
    sampleValue y f h m =
      h ^ (m-(k-1)) * (f (k-1) * (∑ j, (nodeDen y j)⁻¹ * y j ^ m) +
        h ^ 2 * ∑ j, sampleRest y f h j * y j ^ m) := by
  rw [sampleValue, mul_sum, mul_sum (a := h^2), ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [scaledWeight_split hk hi hf, mul_pow, pow_sub₀ _ hh (by omega : k-1 ≤ m)]
  ring

end FlatteningBorderRank.RealExample
end
end
