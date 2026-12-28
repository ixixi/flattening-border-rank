module

public import FlatteningBorderRank.Interpolation.Extraction
public import Mathlib.LinearAlgebra.Lagrange

/-! # Interpolation over the original field

A complex Taylor expansion at i can be prescribed by a polynomial taking
real values at all real arguments. Each extra Taylor coefficient costs two
degrees. This treats each component separately.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open Polynomial

private theorem translate_quadratic :
    taylor Complex.I (X ^ 2 + 1 : ℂ[X]) = X * (X + C (2 * Complex.I)) := by
  have hi : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [map_add, taylor_X_pow, taylor_one, map_one, map_mul, map_ofNat]
  linear_combination hi

/-- Prescribe a complex jet at i by correcting one coefficient at a time.
The correction is real at real arguments, and preserves all lower coefficients. -/
theorem realLift (p : ℂ[X]) (s : ℕ) :
    ∃ q : ℂ[X], q.natDegree ≤ 2*s - 1 ∧
      (∀ x : ℝ, ∃ y : ℝ, q.eval (x : ℂ) = y) ∧ X ^ s ∣ taylor Complex.I q - p := by
  induction s with
  | zero => exact ⟨0,by simp, fun _ => ⟨0, by simp⟩, by simp⟩
  | succ s ih =>
    obtain ⟨q,hdeg,hreal,r,hr⟩ := ih
    let z := -r.eval 0 / (2 * Complex.I) ^ s
    let a : ℂ[X] := C (z.re : ℂ) + C (z.im : ℂ) * X
    refine ⟨q + a * (X ^ 2 + 1) ^ s, ?_, ?_, ?_⟩
    · have ha : a.natDegree ≤ 1 := natDegree_add_le_of_degree_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp))
      have h₂ : (X ^ 2 + 1 : ℂ[X]).natDegree ≤ 2 :=
        natDegree_add_le_of_degree_le (by simp) (by simp)
      apply natDegree_add_le_of_degree_le (by omega)
      apply natDegree_mul_le.trans
      have ht := (natDegree_pow_le (p := (X ^ 2 + 1 : ℂ[X])) (n := s)).trans
        (Nat.mul_le_mul_left _ h₂)
      omega
    · intro x
      obtain ⟨y,hy⟩ := hreal x
      exact ⟨y + (z.re + z.im*x) * (x^2+1)^s, by simp [a,hy]⟩
    · rw [map_add, taylor_mul, taylor_pow, translate_quadratic, mul_pow,
        add_sub_right_comm, hr, mul_left_comm (taylor Complex.I a), ← mul_add, pow_succ]
      apply mul_dvd_mul_left
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_add, eval_mul, taylor_eval, eval_pow,
        eval_add (p := X) (q := C (2 * Complex.I)), eval_X, eval_C, zero_add, zero_add]
      have hza : a.eval Complex.I = z := by simp [a, Complex.re_add_im]
      rw [hza, show z * (2 * Complex.I)^s = -r.eval 0 from
        div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)), add_neg_cancel]

/-- Lifting one affine factor to a polynomial of bounded degree. -/
structure LiftRule {𝕂 : Type} [Field 𝕂] (φ : 𝕂 →+* ℂ) (s n : ℕ) where
  node : ℂ
  lift : ℂ → ℂ → Polynomial ℂ
  atPoint : ℂ → ℂ → ℕ → 𝕂
  degree : ∀ a b, (lift a b).natDegree ≤ n
  value : ∀ a b (j : ℕ), (lift a b).eval (j : ℂ) = φ (atPoint a b j)
  congr : ∀ a b, X ^ s ∣ taylor node (lift a b) - (C a + C b * X)

def complexRule (s : ℕ) : LiftRule (RingHom.id ℂ) s 1 where
  node := 0
  lift a b := C a + C b * X
  atPoint a b j := a + b * j
  degree a b := natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp))
  value _ _ _ := by simp
  congr _ _ := by simp

theorem realRule_exists (s : ℕ) : Nonempty (LiftRule Complex.ofRealHom s (2 * s - 1)) := by
  choose q hdeg hv hc using fun a b : ℂ => realLift (C a + C b * X) s
  choose v hval using fun a b (j : ℕ) => hv a b j
  exact ⟨⟨Complex.I, q, v, hdeg, fun a b j => by simpa using hval a b j, hc⟩⟩

variable {𝕂 ι : Type} [Field 𝕂] {φ : 𝕂 →+* ℂ} {s n : ℕ}

theorem LiftRule.product_congr (R : LiftRule φ s n) (L : Finset ι) (a b : ι → ℂ) :
    X ^ s ∣ taylor R.node (∏ i ∈ L, R.lift (a i) (b i)) -
      ∏ i ∈ L, (C (a i) + C (b i) * X) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | insert i L hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, taylor_mul]
    have hd (A B C D : ℂ[X]) (hAC : X ^ s ∣ A - C) (hBD : X ^ s ∣ B - D) :
        X ^ s ∣ A * B - C * D := by
      rw [show A * B - C * D = (A - C) * B + C * (B - D) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hAC _) (dvd_mul_of_dvd_right hBD _)
    exact hd _ _ _ _ (R.congr _ _) ih

/-- The j-th Lagrange polynomial, translated to the node. -/
def shiftedBasis (z : ℂ) {M : ℕ} (j : Fin (M + 1)) : ℂ[X] :=
  taylor z (Lagrange.basis Finset.univ (fun k : Fin (M+1) => (k.val : ℂ)) j)

theorem interpolate_jet {M : ℕ} (z : ℂ) (q p : ℂ[X]) (hd : q.natDegree ≤ M)
    (h : X ^ s ∣ taylor z q - p) {a : ℕ} (ha : a < s) :
    p.coeff a = ∑ j : Fin (M+1), (shiftedBasis z j).coeff a * q.eval (j.val : ℂ) := by
  let v (j : Fin (M+1)) : ℂ := j.val
  have hi : Set.InjOn v ↑(Finset.univ : Finset (Fin (M+1))) :=
    (show Function.Injective v from fun _ _ h => Fin.ext (Nat.cast_injective h)).injOn
  have hdeg : q.degree < ↑(Finset.univ : Finset (Fin (M+1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
  have he := X_pow_dvd_iff.mp h a ha
  rw [coeff_sub, sub_eq_zero] at he
  rw [← he]
  have hq := congrArg (fun f : ℂ[X] => (taylor z f).coeff a)
    (Lagrange.eq_interpolate (f := q) hi hdeg)
  simpa only [Lagrange.interpolate_apply, map_sum, finsetSum_coeff, taylor_mul,
    taylor_C, coeff_C_mul, shiftedBasis, v, mul_comm] using hq

/-- Ordinary-rank formula for one component and one interpolation direction. -/
theorem LiftRule.extract (R : LiftRule φ s n) (L : Finset ι) (a b : ι → ℂ)
    {k : ℕ} (hk : k < s) :
    (∏ i ∈ L, (C (a i) + C (b i) * X)).coeff k =
      ∑ j : Fin (L.card * n + 1), (shiftedBasis R.node j).coeff k *
        φ (∏ i ∈ L, R.atPoint (a i) (b i) j.val) := by
  have hd : (∏ i ∈ L, R.lift (a i) (b i)).natDegree ≤ L.card * n :=
    natDegree_prod_le _ _ |>.trans ((Finset.sum_le_card_nsmul L _ n
      (fun i _ => R.degree _ _)).trans_eq (by simp))
  rw [interpolate_jet R.node _ _ hd (R.product_congr L a b) hk]
  simp only [eval_prod, R.value, map_prod]

variable {r : ℕ}

def Jet.factor (w : Jet r s) (g : Grid r s true) (u : g.U) {M : ℕ}
    (z : ℂ) (j : Fin (M+1)) : ℂ :=
  ∑ α : Low r s, w.L (MvPolynomial.monomial α.val 1) * g.A α u *
    (shiftedBasis z j).coeff α.val.degree

/-- A single collection of sample points serves all functionals of this order. -/
theorem Jet.ordinary (w : Jet r s) (g : Grid r s true) (R : LiftRule φ s n)
    (p : Multi r) (L : Finset ι) (a b : g.U → ι → ℂ)
    (hp : ∀ u, line (r := r) (g.ξ u) p = ∏ i ∈ L, (C (a u i) + C (b u i) * X)) :
    w.L p = ∑ u, ∑ j : Fin (L.card * n + 1), w.factor g u R.node j *
      φ (∏ i ∈ L, R.atPoint (a u i) (b u i) j.val) := by
  rw [w.expand]
  simp only [g.extract _ p, hp, Finset.mul_sum, factor, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm (f := fun (j : Fin (L.card * n + 1)) (α : Low r s) => _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h : α.val.degree < s
  · rw [R.extract _ _ _ h]
    simp only [Finset.mul_sum, mul_assoc]
  · simp [w.vanish _ (le_of_not_gt h)]

end FlatteningBorderRank
end
end
