module

public import FlatteningBorderRank.Algebra.RealMinimizers
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The torus of minimizers and its symmetric points

Squaring a unit complex number forgets the orientation of its line.
The phase condition then prescribes the product of the squared numbers.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox
open scoped ComplexConjugate

variable {d k : ℕ} {c : ℂ}

theorem circle_pow_surjective (hd : 0 < d) :
    Function.Surjective (fun z : Circle => z ^ d) := by
  intro z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t / d), ?_⟩
  change Circle.exp (t / d) ^ d = _
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

/-- The squared phase equation, including the sign for a purely imaginary number. -/
theorem phase_iff {t : ℂ} (ht : t ≠ 0) (p : Circle) :
    (t * p).re = 0 ↔ p^2 = -Circle.ofConjDivSelf t ht := by
  have hz (z : ℂ) : z.re = 0 ↔ z = -conj z := by
    rw [eq_neg_iff_add_eq_zero, Complex.add_conj, Complex.ofReal_eq_zero]
    simp
  rw [hz, map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
    ← Circle.coe_inj, Circle.coe_pow, Circle.coe_neg]
  change t * (p : ℂ) = -(conj t * (p : ℂ)⁻¹) ↔ (p : ℂ)^2 = -(conj t / t)
  rw [← neg_div, eq_div_iff ht, ← neg_mul, ← div_eq_mul_inv, eq_div_iff p.coe_ne_zero]
  ring_nf

theorem admissible_iff (hc : c ≠ 0) (u : Fin d → Circle) (k : ℕ) :
    admissible c k u ↔ (∏ i, u i ^ 2) =
      -Circle.ofConjDivSelf (c * Complex.I ^ k) (mul_ne_zero hc (pow_ne_zero _ Complex.I_ne_zero)) := by
  have hp : (∏ i, (u i : ℂ)) = ((∏ i, u i : Circle) : ℂ) :=
    (map_prod Circle.coeHom u Finset.univ).symm
  rw [admissible, hp, Finset.prod_pow, ← phase_iff, mul_right_comm]

/-- The orientation of this square root will cancel from the tensor. -/
def lineRoot (z : Circle) : Circle := (circle_pow_surjective (show 0 < 2 by decide) z).choose

theorem lineRoot_sq (z : Circle) : lineRoot z ^ 2 = z :=
  (circle_pow_surjective (show 0 < 2 by decide) z).choose_spec

def lineTrunc (c : ℂ) (k : ℕ) (x : Fin d → Circle) : Arr ℝ (format d) :=
  trunc (fun i => lineRoot (x i)) c k

theorem lineTrunc_sq (c : ℂ) (k : ℕ) (u : Fin d → Circle) :
    lineTrunc c k (fun i => u i ^ 2) = trunc (fun i => u i) c k := by
  refine trunc_sign (fun i => ?_) (fun i => Circle.norm_coe (u i)) c k
  rw [← Circle.coe_pow, lineRoot_sq, Circle.coe_pow]

theorem trunc_continuous (c : ℂ) (k : ℕ) :
    Continuous (fun u : Fin d → Circle => trunc (fun i => u i) c k) := by
  refine continuous_pi fun a => ?_
  simp only [trunc, rot, frame_conj]
  refine continuous_finsetSum _ fun b _ => Continuous.mul ?_ (continuous_finsetProd _ fun i _ => ?_)
  · by_cases h : weight b < k
    · simp only [h, ite_true]
      refine continuous_finsetSum _ fun t _ =>
        continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
      exact (frame_cont _ _).comp (circle_coe_cont.comp (continuous_apply _))
    · simp only [h, ite_false]
      exact continuous_const
  · exact (frame_cont _ _).comp (circle_coe_cont.comp (continuous_apply _))

/-- Continuity descends along the quotient by independent sign changes. -/
theorem lineTrunc_continuous (c : ℂ) (k : ℕ) :
    Continuous (lineTrunc (d := d) c k) := by
  let q (u : Fin d → Circle) := fun i => u i ^ 2
  have hq : Continuous q := continuous_pi fun i => (continuous_apply i).pow _
  have hs : Function.Surjective q := fun x => ⟨fun i => lineRoot (x i), funext fun _ => lineRoot_sq _⟩
  rw [(hq.isClosedMap.isQuotientMap hq hs).continuous_iff]
  have he : (lineTrunc c k ∘ q) = (fun u => trunc (fun i => u i) c k) :=
    funext (lineTrunc_sq c k)
  rw [he]
  exact trunc_continuous c k

theorem lineTrunc_nearest (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d)
    {x : Fin d → Circle} (hx : (∏ i, x i) =
      -Circle.ofConjDivSelf (c * Complex.I ^ k) (mul_ne_zero hc (pow_ne_zero _ Complex.I_ne_zero))) :
    Nearest c k (lineTrunc c k x) := by
  refine (nearest_iff hc hk hkd _).mpr ⟨fun i => lineRoot (x i), ?_, rfl⟩
  simpa only [admissible_iff hc, lineRoot_sq] using hx

theorem lineTrunc_injective (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d)
    {x y : Fin d → Circle} (hx : (∏ i, x i) =
      -Circle.ofConjDivSelf (c * Complex.I ^ k) (mul_ne_zero hc (pow_ne_zero _ Complex.I_ne_zero)))
    (he : lineTrunc c k x = lineTrunc c k y) : x = y := by
  have ha : admissible c k (fun i => lineRoot (x i)) := by
    simpa only [admissible_iff hc, lineRoot_sq] using hx
  funext i
  have h := (trunc_eq_iff hc hk hkd (t := fun i => lineRoot (y i)) ha).mp he i
  rw [← Circle.coe_pow, ← Circle.coe_pow, lineRoot_sq, lineRoot_sq] at h
  exact Circle.ext h

/-- The first line is determined by the other d lines at order d+1. -/
def completeLines (p : Circle) (x : Fin d → Circle) : Fin (d+1) → Circle :=
  Fin.cons (α := fun _ => Circle) (p / ∏ i, x i) x

theorem completeLines_prod (p : Circle) (x : Fin d → Circle) :
    ∏ i, completeLines p x i = p := by
  simp only [completeLines, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, div_mul_cancel]

theorem completeLines_unique {p : Circle} {x : Fin (d+1) → Circle} (h : ∏ i, x i = p) :
    completeLines p (fun i : Fin d => x i.succ) = x := by
  rw [← h, Fin.prod_univ_succ]
  funext i
  cases i using Fin.cases <;> simp [completeLines]

theorem completeLines_continuous (p : Circle) :
    Continuous (completeLines (d := d) p) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases <;> simp only [completeLines, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

/-- At order d+1 there are d independent unoriented lines, each a circle. -/
def minimizerTorus (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d+1) :
    (Fin d → Circle) ≃ₜ {Y : Arr ℝ (format (d+1)) // Nearest c k Y} := by
  let p := -Circle.ofConjDivSelf (c * Complex.I ^ k)
    (mul_ne_zero hc (pow_ne_zero _ Complex.I_ne_zero))
  let f (x : Fin d → Circle) : {Y : Arr ℝ (format (d+1)) // Nearest c k Y} :=
    ⟨_, lineTrunc_nearest hc hk hkd (completeLines_prod p x)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have he' := lineTrunc_injective hc hk hkd (completeLines_prod p x)
        (y := completeLines p y) (congrArg Subtype.val he)
      funext i
      simpa only [completeLines, Fin.cons_succ] using congrFun he' i.succ
    · rintro ⟨Y, hY⟩
      obtain ⟨u, ha, rfl⟩ := (nearest_iff hc hk hkd Y).mp hY
      refine ⟨fun i => u i.succ ^ 2, Subtype.ext ?_⟩
      have hp : ∏ i, u i ^ 2 = p := (admissible_iff hc u k).mp ha
      change lineTrunc c k (completeLines p (fun i : Fin d => u i.succ ^ 2)) = _
      rw [completeLines_unique (x := fun i => u i ^ 2) hp, lineTrunc_sq]
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
  exact ((lineTrunc_continuous c k).comp (completeLines_continuous p)).subtype_mk _

/-- A circle power fiber is a translate of the set of complex d-th roots of unity. -/
theorem circle_power_card (hd : 0 < d) (p : Circle) :
    Nat.card {z : Circle // z ^ d = p} = d := by
  obtain ⟨a, ha⟩ := circle_pow_surjective hd p
  change a ^ d = p at ha
  let S := Polynomial.nthRootsFinset d (1 : ℂ)
  let f (x : {z : Circle // z ^ d = p}) : S :=
    ⟨((x.1 / a : Circle) : ℂ), (Polynomial.mem_nthRootsFinset hd _).mpr (by
      rw [← Circle.coe_pow, div_pow, x.2, ha, div_self', Circle.coe_one])⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      have he1 := congrArg (fun t : S => t.val) he
      have he2 : x.1 / a = y.1 / a := Circle.ext he1
      rw [← div_mul_cancel x.1 a, he2, div_mul_cancel]
    · rintro ⟨z,hz⟩
      have he : z ^ d = 1 := (Polynomial.mem_nthRootsFinset hd _).mp hz
      let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr
        (Complex.norm_eq_one_of_pow_eq_one he hd.ne')⟩
      have hw : w ^ d = 1 := Circle.ext (by rw [Circle.coe_pow, Circle.coe_one]; exact he)
      refine ⟨⟨w * a, by rw [mul_pow, hw, one_mul, ha]⟩, Subtype.ext ?_⟩
      change ((w * a / a : Circle) : ℂ) = z
      rw [mul_div_cancel_right]
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (Complex.isPrimitiveRoot_exp d hd.ne').card_nthRootsFinset

/-- Exactly d of the nearest tensors are invariant under all permutations. -/
theorem symmetric_nearest_card (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d) :
    Nat.card {Y : Arr ℝ (format d) // Nearest c k Y ∧ Symmetric Y} = d := by
  let p := -Circle.ofConjDivSelf (c * Complex.I ^ k)
    (mul_ne_zero hc (pow_ne_zero _ Complex.I_ne_zero))
  let i : Fin d := ⟨0, by omega⟩
  have hp (x : {z : Circle // z ^ d = p}) : ∏ _ : Fin d, x.1 = p := by
    simpa using x.2
  let f (x : {z : Circle // z ^ d = p}) :
      {Y : Arr ℝ (format d) // Nearest c k Y ∧ Symmetric Y} :=
    ⟨_, lineTrunc_nearest hc hk hkd (hp x), fun q => reorder_trunc q _ c k⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      exact congrFun (lineTrunc_injective hc hk hkd (hp x)
        (y := fun _ => y.1) (congrArg Subtype.val he)) i
    · rintro ⟨Y,hY,hS⟩
      obtain ⟨u, ha, rfl⟩ := (nearest_iff hc hk hkd Y).mp hY
      have hs := (symmetric_iff hc hk hkd ha).mp hS
      have he : (fun _ : Fin d => u i ^ 2) = fun j => u j ^ 2 := by
        funext j
        apply Circle.ext
        simpa only [Circle.coe_pow] using hs i j
      have hprod : ∏ j, u j ^ 2 = p := (admissible_iff hc u k).mp ha
      have hu : (u i ^ 2) ^ d = p := by
        rw [← hprod, ← he]
        simp
      refine ⟨⟨u i ^ 2, hu⟩, Subtype.ext ?_⟩
      change lineTrunc c k (fun _ : Fin d => u i ^ 2) = _
      rw [he, lineTrunc_sq]
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  exact circle_power_card (by omega) p

theorem torus (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d) :
    Nonempty ((Fin (d-1) → Circle) ≃ₜ {Y : Arr ℝ (format d) // Nearest c k Y}) := by
  cases d with
  | zero => omega
  | succ d => exact ⟨minimizerTorus hc hk hkd⟩

/-- Angular form of the orientation ambiguity. -/
theorem trunc_angle_eq (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d)
    {θ φ : Fin d → ℝ} (ha : admissible c k (fun i => Circle.exp (θ i))) :
    trunc (fun i => Circle.exp (θ i)) c k = trunc (fun i => Circle.exp (φ i)) c k ↔
      ∀ i, ∃ n : ℤ, θ i = φ i + n * Real.pi := by
  rw [trunc_eq_iff hc hk hkd (t := fun i => Circle.exp (φ i)) ha]
  refine forall_congr' fun i => ?_
  rw [← Circle.coe_pow, ← Circle.coe_pow, Circle.coe_inj, ← Circle.exp_natCast_mul,
    ← Circle.exp_natCast_mul, Circle.exp_eq_exp]
  norm_num
  exact exists_congr fun n => by constructor <;> intro h <;> linarith

/-- Every symmetric nearest tensor is approachable by k signed real powers. -/
theorem Nearest.signed_powers (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d)
    {Y : Arr ℝ (format d)} (hY : Nearest c k Y) (hs : Symmetric Y) (η : ℝ) (hη : 0 < η) :
    ∃ (r : Fin k → ℝ) (w : Fin k → Fin 2 → ℝ),
      sqF (Y - (fun a => ∑ j, r j * ∏ i, w j (a i))) < η := by
  obtain ⟨u, ha, rfl⟩ := (nearest_iff hc hk hkd Y).mp hY
  let i : Fin d := ⟨0, by omega⟩
  have he := (symmetric_iff hc hk hkd ha).mp hs
  rw [trunc_sign (fun j => he j i) (fun _ => Circle.norm_coe (u i)) c k]
  exact symmetric_trunc (Circle.norm_coe (u i)) c k η hη

end FlatteningBorderRank.RealExample
end
end
