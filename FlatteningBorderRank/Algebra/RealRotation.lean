module

public import FlatteningBorderRank.Algebra.RealTail

/-! # Independent changes of orthonormal basis in the binary axes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox
open scoped ComplexConjugate

variable {d : ℕ}

def frame (z : ℂ) (a b : Fin 2) : ℝ :=
  if a = 0 then (if b = 0 then z.re else z.im) else if b = 0 then -z.im else z.re

def weight (a : FullIdx (format d)) : ℕ := ∑ i, (a i).val

def rot (u : Fin d → ℂ) (Y : Arr ℝ (format d)) (a : FullIdx (format d)) : ℝ :=
  ∑ b : FullIdx (format d), Y b * ∏ i, frame (u i) (a i) (b i)

def trunc (u : Fin d → ℂ) (c : ℂ) (k : ℕ) : Arr ℝ (format d) :=
  rot (fun i => conj (u i)) (fun a => if weight a < k then rot u (T d c) a else 0)

theorem rot_sub (u : Fin d → ℂ) (Y Z : Arr ℝ (format d)) :
    rot u (Y - Z) = rot u Y - rot u Z := by
  funext a
  simp only [rot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem frame_conj (z : ℂ) (a b : Fin 2) : frame (conj z) a b = frame z b a := by
  fin_cases a <;> fin_cases b <;> simp [frame]

theorem frame_orth {z : ℂ} (hz : ‖z‖ = 1) (a b : Fin 2) :
    ∑ i, frame z a i * frame z b i = if a = b then 1 else 0 := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, frame, h] <;> nlinarith

variable {u : Fin d → ℂ}

theorem rot_inv (hu : ∀ i, ‖u i‖ = 1) (Y : Arr ℝ (format d)) :
    rot u (rot (fun i => conj (u i)) Y) = Y := by
  funext a
  simp only [rot, frame_conj, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (b : FullIdx (format d)) :
      ∑ x : FullIdx (format d), (∏ i, frame (u i) (b i) (x i)) *
        (∏ i, frame (u i) (a i) (x i)) = if b = a then 1 else 0 := by
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => frame (u i) (b i) j * frame (u i) (a i) j)]
    simp [frame_orth (hu _), Finset.prod_boole, funext_iff]
  simp only [mul_assoc, ← Finset.mul_sum, h]
  simp

theorem rot_conj_inv (hu : ∀ i, ‖u i‖ = 1) (Y : Arr ℝ (format d)) :
    rot (fun i => conj (u i)) (rot u Y) = Y := by
  simpa using rot_inv (u := fun i => conj (u i)) (by simp [hu]) Y

theorem rot_inj (hu : ∀ i, ‖u i‖ = 1) : Function.Injective (rot u) :=
  Function.LeftInverse.injective (rot_conj_inv hu)

theorem rot_trunc (hu : ∀ i, ‖u i‖ = 1) (c : ℂ) (k : ℕ) :
    rot u (trunc u c k) = fun a => if weight a < k then rot u (T d c) a else 0 :=
  rot_inv hu _

theorem rot_sqF (hu : ∀ i, ‖u i‖ = 1) (Y : Arr ℝ (format d)) :
    sqF (rot u Y) = sqF Y := by
  have h (Z : Arr ℝ (format d)) :
      (∑ a, rot u Y a * Z a) = ∑ b, Y b * rot (fun i => conj (u i)) Z b := by
    simp only [rot, frame_conj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  simp only [sqF, Real.norm_eq_abs, sq_abs]
  simpa only [pow_two, rot_conj_inv hu] using h (rot u Y)

theorem frame_v (z : ℂ) (a : Fin 2) :
    ∑ b, v b * (frame z a b : ℂ) = z * Complex.I ^ a.val := by
  fin_cases a <;> apply Complex.ext <;> simp [Fin.sum_univ_two, frame, v, Complex.mul_re,
    Complex.mul_im]

theorem rot_T (u : Fin d → ℂ) (c : ℂ) (a : FullIdx (format d)) :
    rot u (T d c) a = (c * (∏ i, u i) * Complex.I ^ weight a).re := by
  let f (i : Fin d) (b : Fin 2) := v b * (frame (u i) (a i) b : ℂ)
  have h : (∑ b : FullIdx (format d), ∏ i, f i (b i)) =
      (∏ i, u i) * Complex.I ^ weight a := by
    rw [← Fintype.prod_sum f]
    simp only [f, frame_v, Finset.prod_mul_distrib, weight, Finset.prod_pow_eq_pow_sum]
  rw [mul_assoc, ← h, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (∏ i, f i (b i)) = (∏ i, v (b i)) * ↑(∏ i, frame (u i) (a i) (b i))
      by simp [f, Finset.prod_mul_distrib], ← mul_assoc, Complex.mul_re]
  simp only [T, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end FlatteningBorderRank.RealExample
end
end
