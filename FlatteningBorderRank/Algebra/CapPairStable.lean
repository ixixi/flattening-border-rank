module

public import FlatteningBorderRank.Algebra.CapPermutations
public import FlatteningBorderRank.Algebra.CapPairAngle

/-! # A single conjugated factor detects the stabilizer of a pair of powers -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Real
open scoped ComplexConjugate

variable {d k : ℕ} {a θ : ℝ}

/-- Evaluate against the complex product with the conjugate vector at site j. -/
def pairMoment (j : Fin d) (Y : Arr ℝ (format d)) : ℂ :=
  ∑ b, (Y b : ℂ) * ∏ i, if i = j then conj (v (b i)) else v (b i)

theorem pairMoment_factor (j : Fin d) (p : Fin d → Circle) :
    (∏ i, if i = j then conj (p i : ℂ) else (p i : ℂ)) =
      (∏ i, (p i : ℂ)) / (p j : ℂ)^2 := by
  have h (i : Fin d) : (if i = j then conj (p i : ℂ) else (p i : ℂ)) =
      (p i : ℂ) / (if i = j then (p i : ℂ)^2 else 1) := by
    split_ifs
    · rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      have hn := (p i).coe_ne_zero
      field_simp
    · rw [div_one]
  simp only [h, prod_div_distrib, prod_ite_eq', mem_univ, ite_true]

theorem pairMoment_weighted (j : Fin d) (w : Fin k → ℝ) (p : Fin k → Fin d → Circle) :
    pairMoment j (weightedSum w p) =
      ∑ t, (w t : ℂ) * ((∏ i, (p t i : ℂ)) / (p t j : ℂ)^2) := by
  simp only [pairMoment, weightedSum, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_prod, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_assoc, ← mul_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (dir (p t i) b : ℂ) *
    (if i = j then conj (v b) else v b)), ← pairMoment_factor j (p t)]
  refine congrArg ((w t : ℂ) * ·) (prod_congr rfl fun i _ => ?_)
  have h : ∑ x, (dir (p t i) x : ℂ) * v x = (p t i : ℂ) := by
    simp [dir,v,Fin.sum_univ_two]
  by_cases hi : i = j
  · simpa only [ite_eq_left hi, map_sum, map_mul, Complex.conj_ofReal] using congrArg (conj : ℂ → ℂ) h
  · simpa only [ite_eq_right hi] using h

theorem pairMoment_rotate (j : Fin d) (Y : Arr ℝ (format d)) (q : Fin d → Circle)
    (hq : ∏ i, q i = 1) :
    pairMoment j (capRotate q Y) * (q j : ℂ)^2 = pairMoment j Y := by
  have hf (i : Fin d) (x : Fin 2) :
      ∑ b, (frame (q i) x b : ℂ) * (if i = j then conj (v b) else v b) =
        (if i = j then conj (q i : ℂ) else (q i : ℂ)) *
          (if i = j then conj (v x) else v x) := by
    have h : ∑ b, (frame (q i) x b : ℂ) * v b = (q i : ℂ) * v x := by
      have h' := frame_v (q i) x
      rw [show v x = Complex.I^x.val by fin_cases x <;> simp [v]]
      simpa only [mul_comm (v _) _] using h'
    by_cases hi : i = j
    · simpa only [ite_eq_left hi, map_sum, map_mul, Complex.conj_ofReal] using congrArg (conj : ℂ → ℂ) h
    · simpa only [ite_eq_right hi] using h
  have hp : ∏ i, (q i : ℂ) = 1 := (map_prod Circle.coeHom q univ).symm.trans
    (by rw [hq, map_one])
  simp only [pairMoment, capRotate, rot, Circle.coe_inv_eq_conj, frame_conj,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  rw [show (∑ b : FullIdx (format d), (∑ x : FullIdx (format d), (Y x : ℂ) *
      ∏ i, (frame (q i) (x i) (b i) : ℂ)) *
      ∏ i, if i = j then conj (v (b i)) else v (b i)) =
    ∑ x : FullIdx (format d), (Y x : ℂ) *
      ∏ i, ∑ b, (frame (q i) (x i) b : ℂ) * (if i = j then conj (v b) else v b) by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [Fintype.prod_sum (fun i b => (frame (q i) (x i) b : ℂ) *
        (if i = j then conj (v b) else v b))]
      simp only [prod_mul_distrib, mul_sum, mul_assoc]]
  simp only [hf,prod_mul_distrib,pairMoment_factor,hp,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have hn := (q j).coe_ne_zero
  field_simp

/-- An interior separation angle gives the full sign stabilizer at any positive scale. -/
theorem pairStable (hd : 3 ≤ d) (ha : 0 < a) (u : Circle) (hθ : 0 < θ)
    (hp : d*θ < π) (q : Fin d → Circle) (hq : ∏ i, q i = 1) :
    let Y := weightedSum ![a,-a] (fun j (_ : Fin d) => (![u, Circle.exp θ*u] : Fin 2 → Circle) j)
    capRotate q Y = Y ↔ ∀ i, q i ^ 2 = 1 := by
  intro Y
  refine ⟨?_,fun hs => capRotate_sign hq hs Y⟩
  intro he j
  have hn : (Circle.exp θ : ℂ)^(d-2) ≠ 1 := by
    have ht : 0 < ((d-2 : ℕ) : ℝ) * θ := mul_pos (by exact_mod_cast (show 0 < d-2 by omega)) hθ
    have hlt : ((d-2 : ℕ) : ℝ) * θ < π := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 2) hθ.le) hp
    intro h
    rw [← Circle.coe_pow, ← Circle.exp_natCast_mul, Circle.coe_exp] at h
    have hi := congrArg Complex.im h
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at hi
    exact (sin_pos_of_pos_of_lt_pi ht hlt).ne hi.symm
  have hpow (z : Circle) : (z : ℂ)^d / (z : ℂ)^2 = (z : ℂ)^(d-2) :=
    (pow_sub₀ _ z.coe_ne_zero (by omega)).symm
  have hv : pairMoment j Y = a * (u : ℂ)^(d-2) * (1 - (Circle.exp θ : ℂ)^(d-2)) := by
    simp only [Y, pairMoment_weighted, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, prod_const, card_univ, Fintype.card_fin, hpow,
      Circle.coe_mul, mul_pow, Complex.ofReal_neg]
    ring
  have hne : pairMoment j Y ≠ 0 := by
    rw [hv]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
      (pow_ne_zero _ u.coe_ne_zero)) (sub_ne_zero.mpr (Ne.symm hn))
  have hs := pairMoment_rotate j Y q hq
  rw [he] at hs
  apply Circle.ext
  rw [Circle.coe_pow, Circle.coe_one]
  exact mul_left_cancel₀ hne (hs.trans (mul_one _).symm)

end FlatteningBorderRank.RealExample
end
end
