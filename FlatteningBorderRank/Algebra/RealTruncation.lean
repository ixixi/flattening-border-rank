module

public import FlatteningBorderRank.Algebra.RealRotation
public import FlatteningBorderRank.Algebra.RealInterpolation

/-! # Truncating in rotated product bases

A binary word of weight j contributes a coefficient of degree j in the
product curve. Interpolating at k moving nodes recovers the degrees below k.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology
open scoped ComplexConjugate

variable {d k : ℕ} {u : Fin d → ℂ}

/-- Pascal's rule in weighted form, also used for centered moments. -/
theorem pascal_sum (d : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (d+2), ((d+1).choose j : ℝ) * f j) =
      ∑ j ∈ Finset.range (d+1), (d.choose j : ℝ) * (f j + f (j+1)) := by
  rw [Finset.sum_range_succ' _ (d+1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, mul_add, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  have h : (∑ j ∈ Finset.range (d+1), (d.choose j : ℝ) * f j) =
      (∑ j ∈ Finset.range (d+1), (d.choose (j+1) : ℝ) * f (j+1)) + f 0 := by
    have ht := Finset.sum_range_succ' (fun j => (d.choose j : ℝ) * f j) (d+1)
    rw [Finset.sum_range_succ _ (d+1), Nat.choose_eq_zero_of_lt (by omega)] at ht
    simpa using ht
  rw [h]
  ring

theorem weight_cons (a : FullIdx (format d)) (i : Fin 2) :
    weight (Fin.cons (α := fun _ => Fin 2) i a) = i.val + weight a := by
  rw [weight, Fin.sum_univ_succ, weight]
  simp

theorem sum_weight (d : ℕ) (f : ℕ → ℝ) :
    ∑ a : FullIdx (format d), f (weight a) =
      ∑ j ∈ Finset.range (d+1), (d.choose j : ℝ) * f j := by
  induction d generalizing f with
  | zero => simp [weight, FullIdx]
  | succ d ih =>
    let e := Fin.consEquiv (n := d) (fun _ => Fin 2)
    rw [← e.sum_comp (fun a => f (weight a)), Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Finset.sum_add_distrib, pascal_sum]
    simp only [e, Fin.consEquiv_apply, weight_cons, Fin.val_zero, Fin.val_one, zero_add,
      Nat.one_add]
    exact ih (fun j => f j + f (j+1))

theorem normSq_phase (hu : ∀ i, ‖u i‖ = 1) (c : ℂ) (j : ℕ) :
    Complex.normSq (c * (∏ i, u i) * Complex.I ^ j) = Complex.normSq c := by
  simp [Complex.normSq_eq_norm_sq, norm_prod, hu]

theorem phase_pair (hu : ∀ i, ‖u i‖ = 1) (c : ℂ) (j : ℕ) :
    (c * (∏ i, u i) * Complex.I ^ j).re ^ 2 +
      (c * (∏ i, u i) * Complex.I ^ (j+1)).re ^ 2 = Complex.normSq c := by
  rw [pow_succ Complex.I j, ← mul_assoc]
  conv_rhs => rw [← normSq_phase hu c j]
  simp [Complex.mul_re, Complex.normSq_apply, pow_two]
  ring

theorem trunc_error (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1) (c : ℂ) {k : ℕ} (hk : 0 < k) :
    sqF (T d c - trunc u c k) = Complex.normSq c * binTail d k +
      ↑((d-1).choose (k-1)) * (c * (∏ i, u i) * Complex.I ^ k).re ^ 2 := by
  cases d with
  | zero => omega
  | succ d =>
    let a (j : ℕ) := (c * (∏ i, u i) * Complex.I ^ j).re
    let f (j : ℕ) := if j < k then 0 else a j ^ 2
    have h (j : ℕ) : f j + f (j+1) =
        (if k ≤ j then Complex.normSq c else 0) + (if j = k-1 then a k ^ 2 else 0) := by
      by_cases hj : k ≤ j
      · simp only [f, ite_eq_right (show ¬j < k by omega), ite_eq_right (show ¬j+1 < k by omega),
          ite_eq_left hj, ite_eq_right (show j ≠ k-1 by omega), add_zero]
        exact phase_pair hu c j
      by_cases he : j = k-1
      · simp only [f, ite_eq_left (show j < k by omega), show j+1 = k by omega,
          lt_self_iff_false, ite_false, ite_eq_right hj, ite_eq_left he]
      simp [f, hj, he, show j < k by omega, show j+1 < k by omega]
    have hsq (b : FullIdx (format (d+1))) :
        ‖(rot u (T (d+1) c) - rot u (trunc u c k)) b‖ ^ 2 = f (weight b) := by
      rw [rot_trunc hu, Pi.sub_apply]
      simp only [rot_T, Real.norm_eq_abs, sq_abs, f, a]
      split <;> simp
    have htail : (∑ j ∈ Finset.range (d+1), (d.choose j : ℝ) *
        (if k ≤ j then Complex.normSq c else 0)) = Complex.normSq c * binTail (d+1) k := by
      have hf : (Finset.range (d+1)).filter (fun j => k ≤ j) = Finset.Ico k (d+1) := by
        ext i
        simp [and_comm]
      simp only [mul_ite, mul_zero, ← Finset.sum_filter, hf, binTail, Nat.add_sub_cancel,
        Nat.cast_sum, ← Finset.sum_mul, mul_comm]
    have ht : (∑ j ∈ Finset.range (d+1), (d.choose j : ℝ) *
        (if j = k-1 then a k ^ 2 else 0)) = (d.choose (k-1) : ℝ) * a k ^ 2 := by
      by_cases hk' : k-1 < d+1
      · simp [mul_ite, hk']
      simp [mul_ite, hk', Nat.choose_eq_zero_of_lt (show d < k-1 by omega)]
    rw [← rot_sqF hu, rot_sub, sqF]
    simp only [hsq, sum_weight, pascal_sum, h, mul_add, Finset.sum_add_distrib]
    rw [htail, ht, Nat.add_sub_cancel]

open Polynomial

def realNode (ℓ : Fin k) : ℝ := ℓ.val

def lagCoeff (ℓ : Fin k) (j : ℕ) : ℝ :=
  (Lagrange.basis Finset.univ realNode ℓ).coeff j

theorem lagCoeff_exact {b : ℕ} (hb : b < k) (j : ℕ) :
    (∑ ℓ : Fin k, lagCoeff ℓ j * realNode ℓ ^ b) = if b = j then 1 else 0 := by
  have hinj : Function.Injective (realNode (k := k)) := fun _ _ h => Fin.ext (Nat.cast_injective h)
  have hd : (X^b : ℝ[X]).degree < ↑(Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hb
  have he := congrArg (fun p : ℝ[X] => p.coeff j)
    (Lagrange.eq_interpolate (v := realNode) (s := Finset.univ) hinj.injOn hd)
  simpa only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_mul_C, eval_pow,
    eval_X, lagCoeff, mul_comm, coeff_X_pow, eq_comm] using he.symm

def lagWeight (f : ℕ → ℝ) (t : ℝ) (ℓ : Fin k) : ℝ :=
  ∑ j ∈ Finset.range k, f j * lagCoeff ℓ j / t ^ j

theorem lag_limit (k : ℕ) (f : ℕ → ℝ) (b : ℕ) :
    Tendsto (fun t : ℝ => ∑ ℓ : Fin k, lagWeight f t ℓ * (t * realNode ℓ) ^ b)
      (𝓝[≠] 0) (𝓝 (if b < k then f b else 0)) := by
  by_cases hb : b < k
  · rw [ite_eq_left hb]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [lagWeight, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h (j : ℕ) : (∑ ℓ : Fin k, f j * lagCoeff ℓ j / t ^ j * (t * realNode ℓ) ^ b) =
        if b = j then f b else 0 := by
      calc
        _ = f j * t ^ b / t ^ j * ∑ ℓ : Fin k, lagCoeff ℓ j * realNode ℓ ^ b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ℓ _ => by rw [mul_pow]; ring
        _ = _ := by
          rw [lagCoeff_exact hb]
          split
          · subst j
            rw [mul_div_cancel_right₀ _ (pow_ne_zero _ ht'), mul_one]
          · rw [mul_zero]
    simp [h, hb]
  rw [ite_eq_right hb]
  have h (ℓ : Fin k) (j : ℕ) (hj : j ∈ Finset.range k) :
      Tendsto (fun t : ℝ => f j * lagCoeff ℓ j / t ^ j * (t * realNode ℓ) ^ b)
        (𝓝[≠] 0) (𝓝 0) := by
    have hjb := (Finset.mem_range.mp hj).trans_le (le_of_not_gt hb)
    have hh : Tendsto (fun t : ℝ => t ^ (b-j)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [zero_pow (Nat.sub_pos_of_lt hjb).ne'] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ))
          (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id)).pow (b-j)
    have he := hh.const_mul (f j * lagCoeff ℓ j * realNode ℓ ^ b)
    rw [mul_zero] at he
    apply he.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [mul_pow, pow_sub₀ _ (show t ≠ 0 from ht) hjb.le]
    ring
  simpa only [lagWeight, Finset.sum_mul, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun ℓ _ => tendsto_finsetSum (Finset.range k) (h ℓ))

def curve (u : Fin d → ℂ) (t : ℝ) (a : FullIdx (format d)) : ℝ :=
  ∏ i, (frame (u i) 0 (a i) + t * frame (u i) 1 (a i))

theorem rot_curve (hu : ∀ i, ‖u i‖ = 1) (t : ℝ) (a : FullIdx (format d)) :
    rot u (curve u t) a = t ^ weight a := by
  let f (i : Fin d) (b : Fin 2) :=
    (frame (u i) 0 b + t * frame (u i) 1 b) * frame (u i) (a i) b
  have h (i : Fin d) : ∑ b, f i b = t ^ (a i).val := by
    simp only [f, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, frame_orth (hu i)]
    generalize a i = s
    fin_cases s <;> simp
  simp only [rot, curve, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum f]
  simp only [h, Finset.prod_pow_eq_pow_sum, weight]

def truncSample (u : Fin d → ℂ) (c : ℂ) (k : ℕ) (t : ℝ) (a : FullIdx (format d)) : ℝ :=
  ∑ ℓ : Fin k, lagWeight (fun j => (c * (∏ i, u i) * Complex.I ^ j).re) t ℓ *
    curve u (t * realNode ℓ) a

theorem truncSample_rank (hd : 0 < d) (u : Fin d → ℂ) (c : ℂ) (k : ℕ) (t : ℝ) :
    RankLE k (truncSample u c k t) := by
  suffices RankLE (Fintype.card (Fin k)) (truncSample u c k t) by simpa using this
  exact rank_of_weighted hd
    (lagWeight (fun j => (c * (∏ i, u i) * Complex.I ^ j).re) t)
    (fun ℓ i b => frame (u i) 0 b + t * realNode ℓ * frame (u i) 1 b)
    (fun _ => rfl)

theorem truncSample_limit (hu : ∀ i, ‖u i‖ = 1) (c : ℂ) (k : ℕ) :
    Tendsto (fun t => sqF (trunc u c k - truncSample u c k t))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let f (j : ℕ) := (c * (∏ i, u i) * Complex.I ^ j).re
  have hlim (a : FullIdx (format d)) :
      Tendsto (fun t => rot u (truncSample u c k t) a) (𝓝[≠] (0 : ℝ))
        (𝓝 (rot u (trunc u c k) a)) := by
    rw [rot_trunc hu]
    simp only [rot_T]
    apply (lag_limit k f (weight a)).congr
    intro t
    simp only [rot, truncSample, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (FullIdx (format d))))]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← rot_curve hu]
    simp only [rot, Finset.mul_sum, mul_assoc, f]
  have hsq := tendsto_finsetSum Finset.univ fun a _ =>
    ((tendsto_const_nhds (x := rot u (trunc u c k) a)).sub (hlim a)).norm.pow 2
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hsq
  apply hsq.congr
  intro t
  rw [← rot_sqF hu, rot_sub]
  rfl

theorem border_trunc (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1) (c : ℂ) (k : ℕ) :
    BorderRankLE k (trunc u c k) := by
  intro η hη
  obtain ⟨t, ht⟩ := ((truncSample_limit hu c k).eventually_lt_const hη).exists
  exact ⟨_, truncSample_rank hd u c k t, ht⟩

/-- A common rotation uses k signed powers of real vectors, with no
restriction on the size or sign of the coefficients. -/
theorem symmetric_trunc {z : ℂ} (hz : ‖z‖ = 1) (c : ℂ) (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ (r : Fin k → ℝ) (w : Fin k → Fin 2 → ℝ),
      sqF (trunc (fun _ : Fin d => z) c k -
        (fun a => ∑ j, r j * ∏ i, w j (a i))) < η := by
  obtain ⟨t, ht⟩ := ((truncSample_limit (u := fun _ : Fin d => z) (fun _ => hz) c k
    ).eventually_lt_const hη).exists
  exact ⟨lagWeight (fun j => (c * (∏ _ : Fin d, z) * Complex.I ^ j).re) t,
    fun ℓ b => frame z 0 b + t * realNode ℓ * frame z 1 b, ht⟩

end FlatteningBorderRank.RealExample
end
end
