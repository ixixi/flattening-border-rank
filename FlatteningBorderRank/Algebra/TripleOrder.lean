module

public import FlatteningBorderRank.Algebra.TripleLinear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Ordering the three phases -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real
open scoped ComplexConjugate

variable {x y : ℂ} {u v t s : ℝ}

theorem tripleTranslate (x y : ℂ) (u v s : ℝ) :
    ‖x * ↑(u+s) + y * ↑(v+s) - (x+y) * ↑s‖ = tripleV x y u v ∧
    ‖x * (Circle.exp (u+s) : ℂ) + y * (Circle.exp (v+s) : ℂ) -
      (x+y) * (Circle.exp s : ℂ)‖ = tripleS x y u v := by
  constructor
  · unfold tripleV
    rw [Complex.ofReal_add, Complex.ofReal_add]
    congr 1
    ring
  · unfold tripleS
    conv => rhs; rw [← mul_one ‖_‖, ← Circle.norm_coe (Circle.exp s), ← norm_mul]
    rw [Circle.exp_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul]
    congr 1
    ring

theorem tripleMove (hf : tripleFeasible x y) (u v : ℝ) :
    tripleFeasible (-(x+y)) y ∧ tripleV (-(x+y)) y (-u) (v-u) = tripleV x y u v ∧
      tripleS (-(x+y)) y (-u) (v-u) = tripleS x y u v := by
  have e : -(x+y) + y = -x := by ring
  refine ⟨⟨by rw [norm_neg]; exact hf.2.2,hf.2.1,by rw [e,norm_neg]; exact hf.1⟩,?_,?_⟩
  · unfold tripleV
    rw [Complex.ofReal_neg,Complex.ofReal_sub]
    congr 1
    ring
  · unfold tripleS
    rw [sub_eq_add_neg v, Circle.exp_add, Circle.coe_mul]
    conv => lhs; rw [← mul_one ‖_‖, ← Circle.norm_coe (Circle.exp u), ← norm_mul]
    have h : (Circle.exp (-u) : ℂ) * (Circle.exp u : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one]
    congr 1
    linear_combination (-(x+y)+y*(Circle.exp v : ℂ)) * h

/-- Permuting the terms and subtracting the middle phase does not change either cost. -/
theorem tripleOrder (hf : tripleFeasible x y) (u v : ℝ) :
    ∃ (a b : ℂ) (p q : ℝ), tripleFeasible a b ∧ 0 ≤ p ∧ 0 ≤ q ∧
      tripleV a b (-p) q = tripleV x y u v ∧ tripleS a b (-p) q = tripleS x y u v := by
  have aux {x y : ℂ} (hf : tripleFeasible x y) (u v : ℝ) (h : u ≤ v) :
      ∃ (a b : ℂ) (p q : ℝ), tripleFeasible a b ∧ 0 ≤ p ∧ 0 ≤ q ∧
        tripleV a b (-p) q = tripleV x y u v ∧ tripleS a b (-p) q = tripleS x y u v := by
    by_cases hu : 0 ≤ u
    · have he := tripleMove hf u v
      exact ⟨_,_,u,v-u,he.1,hu,sub_nonneg.mpr h,he.2⟩
    by_cases hv : 0 ≤ v
    · exact ⟨_,_,-u,v,hf,by linarith,hv,by rw [neg_neg],by rw [neg_neg]⟩
    have hs : tripleFeasible y x := ⟨hf.2.1,hf.1,by rw [add_comm]; exact hf.2.2⟩
    obtain ⟨ha,hv',hs'⟩ := tripleMove hs v u
    refine ⟨x,-(y+x),v-u,-v,⟨hf.1,ha.1,by rw [add_comm]; exact ha.2.2⟩,
      sub_nonneg.mpr h, by linarith,?_,?_⟩
    · simpa only [neg_sub, tripleV,add_comm] using hv'
    · simpa only [neg_sub, tripleS,add_comm] using hs'
  rcases le_total u v with h|h
  · exact aux hf u v h
  · have hs : tripleFeasible y x := ⟨hf.2.1,hf.1,by rw [add_comm]; exact hf.2.2⟩
    simpa only [tripleV, tripleS, add_comm] using aux hs v u h

theorem tripleChord (hu : 0 ≤ u) (hp : u ≤ 2*π) :
    ‖(Circle.exp u : ℂ) - 1‖ = 2*sin (u/2) := by
  have h : 0 ≤ sin (u/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have he : ‖(Circle.exp u : ℂ) - 1‖ ^ 2 = (2*sin (u/2))^2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, Circle.normSq_coe, map_one, map_one, mul_one,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have e := cos_two_mul' (u/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
    linarith [sin_sq_add_cos_sq (u/2)]
  nlinarith [norm_nonneg ((Circle.exp u : ℂ)-1)]

theorem tripleS_chord (hf : tripleFeasible x y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : u + v = 2*t) (hp : t ≤ π) :
    tripleS x y (-u) v ≤ 4*sin (t/2) := by
  have he : ‖(Circle.exp (-u) : ℂ) - 1‖ = 2*sin (u/2) := by
    rw [Circle.exp_neg, Circle.coe_inv_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub,
      Complex.norm_conj, tripleChord hu (by linarith)]
  unfold tripleS
  rw [show x * (Circle.exp (-u) : ℂ) + y * (Circle.exp v : ℂ) - (x+y) =
    x * ((Circle.exp (-u) : ℂ)-1) + y * ((Circle.exp v : ℂ)-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hf.1)
    (mul_le_of_le_one_left (norm_nonneg _) hf.2.1)).trans
  rw [he,tripleChord hv (by linarith)]
  have h := sin_add_sin (u/2) (v/2)
  rw [show (u/2+v/2)/2 = t/2 by linarith] at h
  have h' := mul_le_of_le_one_right (sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ t/2 by linarith) (by linarith [pi_pos])) (cos_le_one ((u/2-v/2)/2))
  linarith

end FlatteningBorderRank.RealExample
