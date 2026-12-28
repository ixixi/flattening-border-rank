module

public import FlatteningBorderRank.Algebra.TripleCos
public import FlatteningBorderRank.Algebra.TripleTrial

/-! # Realizing a triangle by spreading each angle over the other slots -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Real Filter Topology
open scoped ComplexConjugate

variable {n : ℕ} {A : ℝ}

def tripleScalar (x y : ℂ) : ℝ := (x * conj y).re

def tripleKernel (n : ℕ) (t : ℝ) : ℝ := 1 - cos (t/n) ^ n

def tripleSpread (x y : ℂ) (u v : ℝ) (n : ℕ) : ℝ :=
  -2*(tripleScalar x y * tripleKernel n (u-v) +
    tripleScalar x (-(x+y)) * tripleKernel n u + tripleScalar y (-(x+y)) * tripleKernel n v)

theorem tripleSpread_limit (x y : ℂ) (u v : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) * tripleSpread x y u v n) atTop
      (𝓝 (tripleV x y u v ^ 2)) := by
  have h (z : ℝ) : Tendsto (fun n : ℕ => ((n:ℝ)+1) * tripleKernel n z) atTop (𝓝 (z^2 / 2)) := by
    have ha := (tripleCos z).div_atTop tendsto_natCast_atTop_atTop
    have hb := (tripleCos z).add ha
    rw [add_zero] at hb
    apply hb.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mul_div_cancel_left₀ _ (by positivity), add_mul, one_mul]
    rfl
  have ha := ((((h (u-v)).const_mul (tripleScalar x y)).add
    ((h u).const_mul (tripleScalar x (-(x+y))))).add
    ((h v).const_mul (tripleScalar y (-(x+y))))).const_mul (-2)
  convert ha using 2 with n
  · unfold tripleSpread; ring
  · rw [tripleV, Complex.sq_norm, Complex.normSq_apply]
    simp [tripleScalar,Complex.mul_re,Complex.mul_im]
    ring

def tripleFactor (n : ℕ) (p : Circle) (t : ℝ) : Fin (n+1) → Circle :=
  Fin.cons p (fun _ => Circle.exp (t/n))

theorem tripleFactor_prod (hn : 0 < n) (p : Circle) (t : ℝ) :
    (∏ i, (tripleFactor n p t i : ℂ)) = (p : ℂ) * (Circle.exp t : ℂ) := by
  simp only [Fin.prod_univ_succ, tripleFactor, Fin.cons_zero, Fin.cons_succ, prod_const,
    card_univ, Fintype.card_fin]
  rw [← Circle.coe_pow, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (by positivity)]

theorem tripleFactor_dot (n : ℕ) (p q : Circle) (u v : ℝ) :
    (∏ i, along (tripleFactor n p u i) (tripleFactor n q v i)) =
    along p q * (1 - tripleKernel n (u-v)) := by
  have he (a b : ℝ) : along (Circle.exp a) (Circle.exp b) = cos (a-b) := by
    simp [along,dir,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_sub]
  simp [Fin.prod_univ_succ, tripleFactor, he, tripleKernel,sub_div]

theorem tripleFactor_scalar (q : Circle) (x y : ℂ) (p r : Circle)
    (hp : (‖x‖ : ℂ) * (p : ℂ) = (q : ℂ) * x)
    (hr : (‖y‖ : ℂ) * (r : ℂ) = (q : ℂ) * y) :
    ‖x‖ * ‖y‖ * along p r = tripleScalar x y := by
  have h : (‖x‖ : ℂ) * (p : ℂ) * conj ((‖y‖ : ℂ) * (r : ℂ)) = x * conj y := by
    rw [hp,hr,map_mul,show (q : ℂ)*x*(conj (q:ℂ)*conj y) =
      (q:ℂ)*conj (q:ℂ)*(x*conj y) by ring, Complex.mul_conj, Circle.normSq_coe,
      Complex.ofReal_one,one_mul]
  rw [tripleScalar, ← h]
  simp [along,dir,Complex.mul_re]
  ring

theorem tripleSpread_le (hn : 0 < n) (hA : 0 < A) {x y : ℂ} (hf : tripleFeasible x y)
    (u v : ℝ) :
    tripleMin (n+1) A ≤ tripleSpread x y u v n + 2/A*(3-tripleS x y u v) := by
  let z := -(x+y)
  let b := x * (Circle.exp u : ℂ) + y * (Circle.exp v : ℂ) + z
  obtain ⟨q,hq⟩ : ∃ q : Circle, (q : ℂ) * b = ↑(tripleS x y u v) := by
    change ∃ q : Circle, (q : ℂ) * b = ↑‖b‖
    by_cases h : b = 0
    · exact ⟨1,by simp [h]⟩
    exact ⟨⟨↑‖b‖ / b, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)])⟩,
      div_mul_cancel₀ _ h⟩
  have hp (x : ℂ) : ∃ p : Circle, (‖x‖ : ℂ) * (p : ℂ) = (q : ℂ) * x := by
    by_cases h : x = 0
    · exact ⟨1,by simp [h]⟩
    exact ⟨⟨(q : ℂ)*x/↑‖x‖, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr h)])⟩,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))⟩
  obtain ⟨p,hp'⟩ := hp x
  obtain ⟨r,hr'⟩ := hp y
  obtain ⟨s,hs'⟩ := hp z
  let w := ![‖x‖,‖y‖,‖z‖]
  let a := ![tripleFactor n p u,tripleFactor n r v,tripleFactor n s 0]
  have h : ∀ j, |w j| ≤ 1 := by
    intro j
    have hz : ‖z‖ ≤ 1 := (norm_neg (x+y)).trans_le hf.2.2
    fin_cases j <;> simp [w,abs_of_nonneg (norm_nonneg _),hf.1,hf.2.1,hz]
  apply (tripleMin_le (by omega) hA w a h).trans_eq
  have hg : (∑ j, w j * (∏ i, (a j i : ℂ)).re) = tripleS x y u v := by
    rw [Fin.sum_univ_three]
    change ‖x‖ * (∏ i, (tripleFactor n p u i : ℂ)).re +
      ‖y‖ * (∏ i, (tripleFactor n r v i : ℂ)).re +
      ‖z‖ * (∏ i, (tripleFactor n s 0 i : ℂ)).re = _
    simp only [tripleFactor_prod hn, Circle.exp_zero, Circle.coe_one, mul_one,
      ← Complex.re_ofReal_mul, ← Complex.add_re, ← mul_assoc, hp', hr', hs']
    rw [← Complex.ofReal_re (tripleS x y u v), ← hq]
    unfold b
    ring_nf
  rw [tripleCost, hg, tripleNorm]
  congr 1
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 +
    2*(‖x‖*‖y‖*(∏ i, along (tripleFactor n p u i) (tripleFactor n r v i)) +
      ‖x‖*‖z‖*(∏ i, along (tripleFactor n p u i) (tripleFactor n s 0 i)) +
      ‖y‖*‖z‖*(∏ i, along (tripleFactor n r v i) (tripleFactor n s 0 i))) = _
  rw [tripleFactor_dot, tripleFactor_dot, tripleFactor_dot, sub_zero, sub_zero,
    ← mul_assoc (‖x‖*‖y‖), ← mul_assoc (‖x‖*‖z‖), ← mul_assoc (‖y‖*‖z‖),
    tripleFactor_scalar q x y p r hp' hr', tripleFactor_scalar q x z p s hp' hs',
    tripleFactor_scalar q y z r s hr' hs', Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [tripleSpread,z,tripleScalar,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im]
  ring

end FlatteningBorderRank.RealExample
