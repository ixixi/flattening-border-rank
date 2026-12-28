module

public import FlatteningBorderRank.Algebra.CapSymmetry

/-! # The action of independent rotations on a minimizing decomposition -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

open scoped ComplexConjugate
variable {d k : ℕ} {c : ℂ} {A t : ℝ}
  {w : Fin k → ℝ} {v : Fin k → Fin d → Circle} {u : Fin d → Circle}
  {b : Fin k → ℝ} {x : Fin k → Fin d → ℝ}

/-- Active rotations by the unit complex numbers q. -/
def capRotate (q : Fin d → Circle) (Y : Arr ℝ (format d)) : Arr ℝ (format d) :=
  rot (fun i => (↑((q i)⁻¹) : ℂ)) Y

/-- The tensor has a feasible representation attaining the minimum. -/
def CapMinimum (c : ℂ) (k : ℕ) (A : ℝ) (Y : Arr ℝ (format d)) : Prop :=
  (∃ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle), (∀ j, |w j| ≤ A * ‖c‖) ∧
    Y = weightedSum w v) ∧ gapError c k Y = gap d k c A

theorem capRotate_continuous :
    Continuous (fun z : (Fin d → Circle) × Arr ℝ (format d) => capRotate z.1 z.2) :=
  capRotContinuous.comp (show Continuous (fun z : (Fin d → Circle) × Arr ℝ (format d) =>
    (z.1⁻¹,z.2)) by fun_prop)

theorem capRotate_inverse (u : Fin d → Circle) (Y : Arr ℝ (format d)) :
    capRotate u (rot (fun i => u i) Y) = Y := by
  simpa only [capRotate, Circle.coe_inv_eq_conj] using
    rot_conj_inv (fun i => Circle.norm_coe (u i)) Y

theorem capRotate_one (Y : Arr ℝ (format d)) : capRotate 1 Y = Y := by
  have he : rot (fun i : Fin d => ((1 : Circle) : ℂ)) Y = Y := by
    funext a
    have h (i : Fin d) (b : Fin 2) : frame 1 (a i) b = if a i = b then 1 else 0 := by
      generalize a i = z
      fin_cases z <;> fin_cases b <;> simp [frame]
    simp [rot,h,prod_boole,← funext_iff]
  simpa only [capRotate, Pi.one_apply, inv_one] using he

theorem capRotate_mul (q u : Fin d → Circle) (Y : Arr ℝ (format d)) :
    capRotate (q*u) Y = capRotate q (capRotate u Y) := by
  have hs (q u : Circle) (a b : Fin 2) :
      frame (↑((q*u)⁻¹) : ℂ) a b =
        ∑ x, frame (↑(u⁻¹) : ℂ) x b * frame (↑(q⁻¹) : ℂ) a x := by
    rw [mul_inv, Circle.coe_mul]
    fin_cases a <;> fin_cases b <;> simp [frame, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> ring
  funext a
  simp only [capRotate, rot, Pi.mul_apply, hs, sum_mul]
  rw [sum_comm]
  have he (b : FullIdx (format d)) :
      Y b * (∏ i, ∑ x, frame (↑((u i)⁻¹) : ℂ) x (b i) * frame (↑((q i)⁻¹) : ℂ) (a i) x) =
        ∑ z : FullIdx (format d), Y b * (∏ i, frame (↑((u i)⁻¹) : ℂ) (z i) (b i)) *
          ∏ i, frame (↑((q i)⁻¹) : ℂ) (a i) (z i) := by
    rw [Fintype.prod_sum (fun i x => frame (↑((u i)⁻¹) : ℂ) x (b i) *
      frame (↑((q i)⁻¹) : ℂ) (a i) x)]
    simp only [mul_sum, prod_mul_distrib, mul_assoc]
  exact sum_congr rfl fun b _ => he b

theorem capRotate_weighted (q : Fin d → Circle) (w : Fin k → ℝ) (v : Fin k → Fin d → Circle) :
    capRotate q (weightedSum w v) = weightedSum w (fun j i => q i * v j i) := by
  funext a
  simp only [capRotate, rot, weightedSum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← mul_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => dir (v j i) b * frame (↑((q i)⁻¹) : ℂ) (a i) b)]
  refine congrArg (w j * ·) (prod_congr rfl fun i _ => ?_)
  generalize a i = z
  fin_cases z <;> simp [dir, frame, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im] <;> ring

theorem capRotate_target (q : Fin d → Circle) (hq : ∏ i, q i = 1) (c : ℂ) :
    capRotate q (T d c) = T d c := by
  funext a
  have hp : (∏ i, (↑((q i)⁻¹) : ℂ)) = 1 := by
    have hh := map_prod Circle.coeHom (fun i => (q i)⁻¹) univ
    rw [prod_inv_distrib, hq, inv_one, map_one] at hh
    exact hh.symm
  rw [capRotate, rot_T, hp, mul_one]
  have ht := congrFun (capRotate_one (T d c)) a
  simp only [capRotate, Pi.one_apply, inv_one, rot_T, Circle.coe_one, prod_const_one, mul_one] at ht
  exact ht

theorem CapMinimum.rotate {Y : Arr ℝ (format d)} (h : CapMinimum c k A Y)
    (q : Fin d → Circle) (hq : ∏ i, q i = 1) : CapMinimum c k A (capRotate q Y) := by
  obtain ⟨⟨w,v,hw,rfl⟩,he⟩ := h
  refine ⟨⟨w,_,hw,capRotate_weighted q w v⟩,?_⟩
  rw [← he,gapError,gapError,← capRotate_target q hq c]
  have ht := capRotate_target q hq c
  conv_rhs => rw [ht]
  rw [capRotate, capRotate, ← rot_sub, rot_sqF (fun i => Circle.norm_coe ((q i)⁻¹))]

theorem capRotate_reorder (q : Fin d → Circle) (p : Equiv.Perm (Fin d))
    (Y : Arr ℝ (format d)) :
    reorder p (capRotate q Y) = capRotate (q ∘ p) (reorder p Y) :=
  reorder_rot p _ _

/-- The even sign changes act trivially on every tensor. -/
theorem capRotate_sign {q : Fin d → Circle} (hq : ∏ i, q i = 1) (hs : ∀ i, q i ^ 2 = 1)
    (Y : Arr ℝ (format d)) : capRotate q Y = Y := by
  have he (i) : (↑((q i)⁻¹) : ℂ)^2 = (↑((1 : Circle)⁻¹) : ℂ)^2 := by
    rw [← Circle.coe_pow, inv_pow, hs i, inv_one, Circle.coe_one, one_pow]
  obtain ⟨r,_,hr⟩ := rot_sign he
  have h (X : Arr ℝ (format d)) (a) : capRotate q X a = r * X a := by
    have h1 := congrFun (capRotate_one X) a
    exact (hr X a).trans (congrArg (r * ·) h1)
  have ht := h (T d 1) (gapWord ∅)
  rw [capRotate_target q hq] at ht
  have h1 : T d 1 (gapWord ∅) = 1 := by simp [T,gapWord,v]
  rw [h1,mul_one] at ht
  exact funext fun a => by rw [h,← ht,one_mul]

theorem capRotate_trunc {q : Fin d → Circle} (hq : ∏ i, q i = 1)
    (u : Fin d → Circle) (c : ℂ) (k : ℕ) :
    capRotate q (trunc (fun i => u i) c k) = trunc (fun i => ↑(q i * u i)) c k := by
  have h (t : Fin d → Circle) :
      trunc (fun i => t i) c k = capRotate t
        (fun a => if weight a < k then rot (fun i => t i) (T d c) a else 0) := by
    simp only [trunc, capRotate, Circle.coe_inv_eq_conj]
  have hp : ∏ i, (q i : ℂ) = 1 := by
    have hh := map_prod Circle.coeHom q univ
    rw [hq, map_one] at hh
    exact hh.symm
  rw [h u,h (fun i => q i * u i),← capRotate_mul]
  simp only [rot_T, Circle.coe_mul, prod_mul_distrib, hp, one_mul]
  rfl

theorem capRotate_cancel {q u : Fin d → Circle} {Y : Arr ℝ (format d)} :
    capRotate q Y = capRotate u Y ↔ capRotate (q/u) Y = Y := by
  constructor
  · intro h
    rw [div_eq_mul_inv, mul_comm, capRotate_mul, h, ← capRotate_mul, inv_mul_cancel, capRotate_one]
  · intro h
    rw [← div_mul_cancel q u, mul_comm, capRotate_mul, h]

theorem symmWeighted (w : Fin k → ℝ) (z : Fin k → Circle) :
    Symmetric (weightedSum w (fun j (_ : Fin d) => z j)) := by
  intro p
  funext a
  simp only [reorder, weightedSum]
  exact sum_congr rfl fun j _ => congrArg (w j * ·) (Equiv.prod_comp p.symm
    (fun i => dir (z j) (a i)))

end FlatteningBorderRank.RealExample
end
end
