module

public import FlatteningBorderRank.Algebra.RealExample
public import Mathlib.LinearAlgebra.Lagrange

/-! # Sharp real rank and approximation error for the real-part family -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Polynomial Filter Topology

variable {n d : ℕ}

def node (j : Fin n) : ℂ := j.val

theorem node_inj : Function.Injective (node (n := n)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

def basisPoly (j : Fin n) : ℂ[X] := Lagrange.basis Finset.univ node j

theorem basisPoly_degree (j : Fin n) : (basisPoly j).natDegree < n := by
  rw [basisPoly, Lagrange.natDegree_basis node_inj.injOn (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]
  have := j.isLt
  omega

theorem interpolate_power {k : ℕ} (h : k < n) (z : ℂ) :
    z ^ k = ∑ j : Fin n, (basisPoly j).eval z * node j ^ k := by
  have hd : (X^k : ℂ[X]).degree < ↑(Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr h
  have he := congrArg (eval z)
    (Lagrange.eq_interpolate (v := node) (s := Finset.univ) node_inj.injOn hd)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, basisPoly, mul_comm] using he

def zeros (a : Fin n → Fin 2) : ℕ := (Finset.univ.filter fun i => a i = 0).card

theorem zeros_le (a : Fin n → Fin 2) : zeros a ≤ n := by
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem zeros_eq (a : Fin n → Fin 2) : zeros a = n ↔ a = 0 := by
  have h := Finset.card_filter_eq_iff (s := Finset.univ) (p := fun i => a i = 0)
  simpa [zeros, funext_iff] using h

theorem product_pow {K : Type} [CommMonoid K] (z : K) (a : Fin n → Fin 2) :
    (∏ i, if a i = 0 then z else 1) = z ^ zeros a := by
  rw [Finset.prod_ite]
  simp [zeros]

theorem product_v (a : Fin n → Fin 2) :
    (∏ i, v (a i)) = Complex.I ^ n * (-Complex.I) ^ zeros a := by
  calc
    _ = ∏ i, Complex.I * (if a i = 0 then -Complex.I else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      unfold v
      split_ifs <;> simp
    _ = _ := by rw [Finset.prod_mul_distrib, product_pow]; simp

private theorem re_sum {ι : Type} [Fintype ι] (f : ι → ℂ) :
    (∑ j, f j).re = ∑ j, (f j).re := map_sum Complex.reAddGroupHom f _

private theorem re_times_real (z : ℂ) (x : ℝ) : (z * x).re = z.re * x := by
  simp [Complex.mul_re]

/-- Interpolate the last d-1 axes and absorb the coefficients on the first. -/
theorem real_rank (hd : 0 < d) (c : ℂ) : RankLE d (T d c) := by
  cases d with
  | zero => omega
  | succ n =>
    let w (j : Fin (n+1)) (b : Fin 2) :=
      (c * v b * Complex.I^n * (basisPoly j).eval (-Complex.I)).re
    refine ⟨n+1, le_rfl, fun j i b =>
      if i = 0 then w j b else if b = 0 then j.val else 1, fun a => ?_⟩
    let b (i : Fin n) := a i.succ
    have h := interpolate_power (Nat.lt_succ_of_le (zeros_le b)) (-Complex.I)
    rw [T, Fin.prod_univ_succ, product_v b, h, ← mul_assoc, ← mul_assoc, Finset.mul_sum, re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [ite_true, Fin.succ_ne_zero, ite_false]
    change (_ * ((basisPoly j).eval (-Complex.I) * node j ^ zeros b)).re =
      w j (a 0) * ∏ i, if b i = 0 then (j.val : ℝ) else 1
    rw [product_pow, ← mul_assoc]
    simpa only [node, Complex.ofReal_pow, Complex.ofReal_natCast, w] using
      re_times_real (c * v (a 0) * Complex.I^n * (basisPoly j).eval (-Complex.I)) ((j.val : ℝ) ^ zeros b)

/-- The moving nodes are t j, where j ranges from 0 to n-1. -/
def sampleWeight (j : Fin n) (t : ℝ) : ℝ :=
  (Complex.I ^ (n+1) * (basisPoly j).eval (-Complex.I / (t : ℂ))).re

def moment (n k : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin n, sampleWeight j t * (t * j.val) ^ k

def target (n k : ℕ) : ℝ := (Complex.I ^ (n+1) * (-Complex.I) ^ k).re

theorem moment_exact {k : ℕ} (hk : k < n) {t : ℝ} (ht : t ≠ 0) :
    moment n k t = target n k := by
  have he : (-Complex.I)^k = ((-Complex.I)/(t : ℂ))^k * (t : ℂ)^k := by
    rw [← mul_pow, div_mul_cancel₀ _ (by exact_mod_cast ht)]
  rw [target, he, interpolate_power hk, Finset.sum_mul, Finset.mul_sum, re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold sampleWeight
  rw [← re_times_real]
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_pow, node]
  congr 1
  ring

private theorem polynomial_decay (p : ℂ[X]) (k : ℕ) (hk : p.natDegree < k) :
    Tendsto (fun t : ℝ => p.eval (-Complex.I/(t : ℂ)) * (t : ℂ)^k)
      (𝓝[≠] 0) (𝓝 0) := by
  let f (j : ℕ) (t : ℝ) := p.coeff j * (-Complex.I)^j * (t : ℂ)^(k-j)
  have h (j : ℕ) (hj : j ∈ Finset.range k) :
      Tendsto (f j) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hz : k-j ≠ 0 := (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)).ne'
    have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({0}ᶜ : Set ℝ)) (Complex.continuous_ofReal.tendsto 0)
    simpa only [f, zero_pow hz, mul_zero] using
      (ht.pow (k-j)).const_mul (p.coeff j * (-Complex.I)^j)
  have hu := tendsto_finsetSum (Finset.range k) h
  rw [Finset.sum_const_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 from ht)
  rw [eval_eq_sum_range' hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold f
  rw [pow_sub₀ _ ht' (Finset.mem_range.mp hj).le, div_pow, div_eq_mul_inv]
  ring

theorem moment_limit (n k : ℕ) :
    Tendsto (moment n k) (𝓝[≠] (0 : ℝ)) (𝓝 (if k < n then target n k else 0)) := by
  by_cases hk : k < n
  · rw [ite_eq_left hk]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (moment_exact hk ht).symm
  rw [ite_eq_right hk]
  have h (j : Fin n) : Tendsto (fun t : ℝ => sampleWeight j t * (t * j.val)^k)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hdeg := (basisPoly_degree j).trans_le (le_of_not_gt hk)
    have hc := ((polynomial_decay (basisPoly j) k hdeg).const_mul (Complex.I ^ (n+1))).mul_const
      ((j.val : ℂ)^k)
    have hr := (Complex.continuous_re.tendsto _).comp hc
    simp only [mul_zero, zero_mul, Complex.zero_re] at hr
    apply hr.congr'
    apply Eventually.of_forall
    intro t
    dsimp only [Function.comp_apply]
    rw [sampleWeight, ← re_times_real]
    simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_pow, mul_assoc]
  unfold moment
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun j _ => h j)

theorem target_last (n : ℕ) : target n n = 0 ∧ target n (n+1) = 1 := by
  have h : Complex.I * (-Complex.I) = 1 := by simp
  constructor
  · rw [target, pow_succ', mul_assoc, ← mul_pow, h, one_pow, mul_one, Complex.I_re]
  · rw [target, ← mul_pow, h, one_pow, Complex.one_re]

def tail (a : FullIdx (format (n+1))) : Fin n → Fin 2 := fun i => a i.succ

/-- The missing product supported on the all-zero tail. -/
def defect (n : ℕ) (c : ℂ) : Arr ℝ (format (n+1)) :=
  fun a => if tail a = 0 then (c * v (a 0)).re else 0

def recovery (n : ℕ) (c : ℂ) (t : ℝ) : Arr ℝ (format (n+1)) :=
  fun a => (c * v (a 0)).re * moment n (zeros (tail a) + 1) t +
    (c * v (a 0)).im * moment n (zeros (tail a)) t

theorem recovery_rank (n : ℕ) (c : ℂ) (t : ℝ) : RankLE n (recovery n c t) := by
  let w (j : Fin n) (i : Fin (n+1)) (b : Fin 2) : ℝ :=
    if i = 0 then (c * v b).re * (t * j.val) + (c * v b).im
    else if b = 0 then t * j.val else 1
  suffices RankLE (Fintype.card (Fin n)) (recovery n c t) by simpa using this
  apply rank_of_weighted (Nat.succ_pos _) (fun j : Fin n => sampleWeight j t) w
  intro a
  rw [recovery, moment, moment, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_succ]
  have h : (∏ i : Fin n, w j i.succ (a i.succ)) = (t * j.val) ^ zeros (tail a) := by
    simp only [w, Fin.succ_ne_zero, ite_false]
    exact product_pow (t * j.val) (tail a)
  rw [h, pow_succ]
  simp only [w, ite_true]
  ring

theorem T_entry (a : FullIdx (format (n+1))) (c : ℂ) :
    T (n+1) c a = (c * v (a 0)).re * target n (zeros (tail a) + 1) +
      (c * v (a 0)).im * target n (zeros (tail a)) := by
  let z := c * v (a 0)
  let k := zeros (tail a)
  have hI : Complex.I * (-Complex.I) = 1 := by simp
  have he : z * (Complex.I^n * (-Complex.I)^k) =
      ((z.re : ℂ) * (Complex.I^(n+1) * (-Complex.I)^(k+1)) +
       (z.im : ℂ) * (Complex.I^(n+1) * (-Complex.I)^k)) := by
    rw [pow_succ, pow_succ, mul_mul_mul_comm (Complex.I ^ n) Complex.I _ (-Complex.I), hI,
      mul_one]
    linear_combination -(Complex.I^n * (-Complex.I)^k) * Complex.re_add_im z
  rw [T, Fin.prod_univ_succ]
  erw [product_v (tail a), ← mul_assoc]
  change (z * (Complex.I^n * (-Complex.I)^k)).re = _
  rw [he, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rfl

theorem recovery_limit (n : ℕ) (c : ℂ) (a : FullIdx (format (n+1))) :
    Tendsto (fun t => recovery n c t a) (𝓝[≠] (0 : ℝ))
      (𝓝 ((T (n+1) c - defect n c) a)) := by
  let k := zeros (tail a)
  let z := c * v (a 0)
  have hm := ((moment_limit n (k+1)).const_mul z.re).add ((moment_limit n k).const_mul z.im)
  have hk : k ≤ n := zeros_le _
  have hz : tail a = 0 ↔ k = n := (zeros_eq _).symm
  rw [Pi.sub_apply, T_entry, defect]
  change Tendsto _ _ (𝓝 (z.re * target n (k+1) + z.im * target n k -
    if tail a = 0 then z.re else 0))
  by_cases h : k = n
  · simpa [recovery, z, k, show zeros (tail a) = n from h, hz.mpr h,
      target_last, zeros] using hm
  have hk' : k < n := by omega
  by_cases hs : k+1 = n
  · rw [ite_eq_right (mt hz.mp h), sub_zero, hs, (target_last n).1, mul_zero, zero_add]
    simp only [hs, lt_self_iff_false, ite_false, hk', ite_true, mul_zero, zero_add] at hm
    simpa only [recovery, z, k, show zeros (tail a) + 1 = n from hs, zero_add, mul_zero] using hm
  · rw [ite_eq_right (mt hz.mp h), sub_zero]
    simpa only [recovery, z, k, ite_eq_left (show zeros (tail a)+1 < n from (by change k+1 < n; omega)),
      ite_eq_left hk'] using hm

theorem defect_error (n : ℕ) (c : ℂ) : sqF (defect n c) = Complex.normSq c := by
  have h (a : FullIdx (format n)) (i : Fin 2) :
      tail (Fin.cons (α := fun _ => Fin 2) i a) = a := by
    funext j
    simp [tail]
  rw [sqF_head, Finset.sum_eq_single_of_mem (0 : FullIdx (format n)) (Finset.mem_univ _)]
  · simp [defect, h, v, Complex.mul_re, Complex.normSq_apply]
    ring
  · intro a _ ha
    simp [defect,h,ha]

theorem recovery_error_limit (n : ℕ) (c : ℂ) :
    Tendsto (fun t => sqF (T (n+1) c - recovery n c t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (Complex.normSq c)) := by
  have h := tendsto_finsetSum Finset.univ fun a _ =>
    ((tendsto_const_nhds (x := T (n+1) c a)).sub (recovery_limit n c a)).norm.pow 2
  rw [← defect_error n c]
  simpa [sqF] using h

/-- The separation bound is sharp as an infimum, for every complex phase. -/
theorem separation_sharp (hd : 0 < d) (c : ℂ) (η : ℝ) (hη : Complex.normSq c < η) :
    ∃ Y : Arr ℝ (format d), RankLE (d - 1) Y ∧ sqF (T d c - Y) < η := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨t, ht⟩ := ((recovery_error_limit n c).eventually_lt_const hη).exists
    exact ⟨recovery n c t, recovery_rank n c t, ht⟩

theorem best_border_approximation (hd : 0 < d) (c : ℂ) :
    ∃ Y : Arr ℝ (format d), BorderRankLE (d - 1) Y ∧ sqF (T d c - Y) = Complex.normSq c := by
  cases d with
  | zero => omega
  | succ n =>
    refine ⟨T (n+1) c - defect n c, ?_, by rw [sub_sub_cancel, defect_error]⟩
    intro η hη
    have h : Tendsto (fun t => sqF ((T (n+1) c - defect n c) - recovery n c t))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have ht := tendsto_finsetSum Finset.univ fun a _ =>
        ((tendsto_const_nhds (x := (T (n+1) c - defect n c) a)).sub
          (recovery_limit n c a)).norm.pow 2
      simpa [sqF] using ht
    obtain ⟨t, ht⟩ := (h.eventually_lt_const hη).exists
    exact ⟨recovery n c t, recovery_rank n c t, ht⟩

/-- Continuity transfers the same lower bound to the closed real border-rank locus. -/
theorem border_separation (hd : 0 < d) (c : ℂ) {Y : Arr ℝ (format d)}
    (hY : BorderRankLE (d - 1) Y) : Complex.normSq c ≤ sqF (T d c - Y) := by
  by_contra! h
  let f (Z : Arr ℝ (format d)) := sqF (T d c - Z)
  have hc : Continuous f := by
    unfold f sqF
    simp only [Pi.sub_apply]
    fun_prop
  obtain ⟨δ,hδ,hprop⟩ := Metric.eventually_nhds_iff.mp ((hc.tendsto Y).eventually_lt_const h)
  obtain ⟨Z,hZ,herr⟩ := hY (δ ^ 2) (pow_pos hδ _)
  have hz : dist Z Y < δ := by
    rw [dist_comm, dist_pi_lt_iff hδ]
    intro a
    rw [dist_eq_norm]
    have hl : ‖Y a - Z a‖ ^ 2 ≤ sqF (Y - Z) :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖(Y - Z) i‖) (Finset.mem_univ a)
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hl.trans_lt herr)
  exact (hprop hz).not_ge (separation hd c hZ)

end FlatteningBorderRank.RealExample
end
end
