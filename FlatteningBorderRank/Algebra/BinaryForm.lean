module

public import FlatteningBorderRank.Algebra.RealTorus
public import FlatteningBorderRank.Algebra.RealCases

/-! # Real binary forms and the Bombieri–Weyl metric

A symmetric array represents its diagonal polynomial. The ordinary
monomial coefficient is the sum over all words with the same weight.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset

variable {d : ℕ} {Y Z : Arr ℝ (format d)}

def binaryEval (Y : Arr ℝ (format d)) (v : Fin 2 → ℝ) : ℝ :=
  ∑ a, Y a * ∏ i, v (a i)

def binaryCoeff (Y : Arr ℝ (format d)) (m : ℕ) : ℝ :=
  ∑ a, if weight a = m then Y a else 0

def bombieriDist (Y Z : Arr ℝ (format d)) : ℝ :=
  Real.sqrt (∑ m ∈ range (d+1), (binaryCoeff (Y-Z) m)^2 / (d.choose m : ℝ))

theorem Symmetric.rotate (hY : Symmetric Y) (z : Circle) :
    Symmetric (rot (fun _ => z) Y) := by
  intro p
  rw [reorder_rot, hY p]

theorem Symmetric.sub (hY : Symmetric Y) (hZ : Symmetric Z) : Symmetric (Y-Z) := by
  intro p
  rw [reorder_sub, hY p, hZ p]

/-- Two binary words of equal weight differ by a permutation of slots. -/
theorem Symmetric.eq_of_weight (hY : Symmetric Y) {a b : FullIdx (format d)}
    (h : weight a = weight b) : Y a = Y b := by
  have hc (x : FullIdx (format d)) : Fintype.card {i // x i = 1} = weight x := by
    rw [Fintype.card_subtype, card_filter, weight]
    refine sum_congr rfl fun i _ => ?_
    generalize x i = j
    fin_cases j <;> rfl
  let e := Fintype.equivOfCardEq ((hc a).trans (h.trans (hc b).symm))
  let f : {i // ¬a i = 1} ≃ {i // ¬b i = 1} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl,
      Fintype.card_subtype_compl, hc, hc, h])
  let p := Equiv.subtypeCongr e f
  have he : (fun i => b (p i)) = a := by
    funext i
    by_cases hi : a i = 1
    · have hp : p i = e ⟨i,hi⟩ := by
        simp [p, Equiv.subtypeCongr, Equiv.sumCompl, hi]
      rw [hp, hi]
      exact (e ⟨i,hi⟩).property
    · have hp : p i = f ⟨i,hi⟩ := by
        simp [p, Equiv.subtypeCongr, Equiv.sumCompl, hi]
      rw [hp]
      have hz (x : Fin 2) (hx : x ≠ 1) : x = 0 := by omega
      exact (hz _ (f ⟨i,hi⟩).property).trans (hz _ hi).symm
  have hr := congrFun (hY p.symm) b
  change Y (fun i => b (p i)) = Y b at hr
  rwa [he] at hr

theorem Symmetric.coeff (hY : Symmetric Y) (a : FullIdx (format d)) :
    binaryCoeff Y (weight a) = (d.choose (weight a) : ℝ) * Y a := by
  have h : binaryCoeff Y (weight a) =
      ∑ b : FullIdx (format d), if weight b = weight a then Y a else 0 := by
    refine sum_congr rfl fun b _ => ?_
    split
    · rename_i he
      exact hY.eq_of_weight he
    · rfl
  rw [h, sum_weight d (fun j => if j = weight a then Y a else 0)]
  simp [mul_ite, Nat.lt_succ_of_le (weight_le a)]

theorem binaryCoeff_unique (d : ℕ) (p : ℕ → ℝ) :
    ∃! Y : Arr ℝ (format d), Symmetric Y ∧ ∀ m ≤ d, binaryCoeff Y m = p m := by
  let Y : Arr ℝ (format d) := fun a => p (weight a) / d.choose (weight a)
  refine ⟨Y, ⟨?_, ?_⟩, ?_⟩
  · intro q
    funext a
    simp only [reorder, Y, weight, q.symm.sum_comp (fun i => (a i).val)]
  · intro m hm
    have hp : (d.choose m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hm)).ne'
    rw [binaryCoeff, sum_weight d (fun j => if j = m then p j / d.choose j else 0)]
    simp [mul_ite, Nat.lt_succ_of_le hm, mul_div_cancel₀ _ hp]
  · rintro Z ⟨hZ, hp⟩
    funext a
    dsimp [Y]
    rw [← hp _ (weight_le a), hZ.coeff a, mul_div_cancel_left₀ _
      (Nat.cast_pos.mpr (Nat.choose_pos (weight_le a))).ne']

theorem bombieriDist_eq (hY : Symmetric Y) (hZ : Symmetric Z) :
    bombieriDist Y Z = Real.sqrt (sqF (Y-Z)) := by
  rw [bombieriDist, sqF]
  congr 1
  let f (j : ℕ) := (binaryCoeff (Y-Z) j / d.choose j)^2
  have he (a : FullIdx (format d)) : ‖(Y-Z) a‖^2 = f (weight a) := by
    rw [Real.norm_eq_abs, sq_abs]
    unfold f
    rw [(hY.sub hZ).coeff, mul_div_cancel_left₀ _
      (Nat.cast_pos.mpr (Nat.choose_pos (weight_le a))).ne']
  simp only [he, sum_weight]
  refine sum_congr rfl fun j hj => ?_
  have hp : (d.choose j : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj)))).ne'
  unfold f
  field_simp

theorem binaryEval_expand (Y : Arr ℝ (format d)) (v : Fin 2 → ℝ) :
    binaryEval Y v =
      ∑ j ∈ range (d+1), binaryCoeff Y j * v 0 ^ (d-j) * v 1 ^ j := by
  simp only [binaryEval, binaryCoeff, sum_mul]
  rw [sum_comm (s := range (d+1))]
  refine sum_congr rfl fun a _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, Nat.lt_succ_of_le (weight_le a),
    ite_true, mul_assoc]
  congr 1
  have hs : (∑ i, (1-(a i).val)) = d - weight a := by
    rw [sum_tsub_distrib univ (fun i _ => by exact Nat.le_of_lt_succ (a i).isLt), weight]
    simp
  rw [← hs, weight, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  generalize a i = b
  fin_cases b <;> simp

theorem binaryEval_T (d : ℕ) (c : ℂ) (x : Fin 2 → ℝ) :
    binaryEval (T d c) x = (c * scalar x ^ d).re := by
  have hs : (∑ j, v j * (x j : ℂ)) = scalar x := by
    apply Complex.ext <;> simp [Fin.sum_univ_two, v, scalar]
  have hp : (∑ a : FullIdx (format d), ∏ i, v (a i) * (x (a i) : ℂ)) = scalar x ^ d := by
    rw [← Fintype.prod_sum (fun (_ : Fin d) (j : Fin 2) => v j * (x j : ℂ))]
    simp [hs]
  rw [← hp, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_mul_distrib, ← Complex.ofReal_prod, ← mul_assoc, Complex.mul_re]
  simp only [T, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Coordinates in the frame with first vector z and second vector iz. -/
def framePoint (z : Circle) (x y : ℝ) (i : Fin 2) : ℝ :=
  x * frame z 0 i + y * frame z 1 i

theorem binaryEval_frame (Y : Arr ℝ (format d)) (z : Circle) (x y : ℝ) :
    binaryEval Y (framePoint z x y) = binaryEval (rot (fun _ => z) Y) ![x,y] := by
  simp only [binaryEval, rot, sum_mul]
  rw [sum_comm (s := (univ : Finset (FullIdx (format d)))) (t := univ)
    (f := fun a b => Y b * (∏ i, frame z (a i) (b i)) * ∏ i, ![x,y] (a i))]
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_assoc, ← prod_mul_distrib, ← mul_sum]
  rw [← Fintype.prod_sum (fun i j => frame z j (b i) * ![x,y] j)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp [framePoint, Fin.sum_univ_two, mul_comm]

theorem framePoint_all (z : Circle) (v : Fin 2 → ℝ) :
    framePoint z (∑ i, frame z 0 i * v i) (∑ i, frame z 1 i * v i) = v := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  funext i
  fin_cases i <;> simp [framePoint, frame, Fin.sum_univ_two]
  · linear_combination v 0 * hz
  · linear_combination v 1 * hz

theorem framePoint_root (w : Circle) : ∃ z : Circle, framePoint z 0 1 = dir w := by
  let z : Circle := ⟨(-Complex.I) * w, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  refine ⟨z, ?_⟩
  funext i
  fin_cases i <;> simp [framePoint, frame, dir, z]

end FlatteningBorderRank.RealExample
end
end
