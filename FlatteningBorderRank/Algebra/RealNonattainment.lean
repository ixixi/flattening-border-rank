module

public import FlatteningBorderRank.Algebra.RealExample

/-! # Nonattainment of the real rank-constrained error bound

Equality forces every first factor in the proposed decomposition to
annihilate the error. A nonzero column of the error would then annihilate
the entire approximation, contradicting the norm of the contracted tensor.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox

variable {d s : ℕ}

/-- Each first-axis column has squared Euclidean norm equal to the
squared modulus of the complex amplitude. -/
theorem sqF_T (hd : 0 < d) (c : ℂ) :
    sqF (T d c) = 2 ^ (d - 1) * Complex.normSq c := by
  cases d with
  | zero => omega
  | succ d =>
    rw [sqF_head]
    have hcol (a : FullIdx (format d)) :
        (T (d+1) c (Fin.cons (α := fun _ => Fin 2) 0 a))^2 +
        (T (d+1) c (Fin.cons (α := fun _ => Fin 2) 1 a))^2 = Complex.normSq c := by
      let z := c * ∏ i, v (a i)
      have h : Complex.normSq z = Complex.normSq c := by
        have hv (i : Fin 2) : Complex.normSq (v i) = 1 := by
          unfold v
          split <;> simp
        simp [z, map_prod, hv]
      rw [← h, Complex.normSq_apply]
      unfold T
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, show v 0 = 1 by simp [v],
        show v 1 = Complex.I by simp [v], one_mul]
      rw [mul_left_comm c Complex.I]
      change z.re ^ 2 + (Complex.I * z).re ^ 2 = _
      simp [Complex.mul_re, pow_two]
    simp only [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [FullIdx, format]

def perp (x : Fin 2 → ℝ) (i : Fin 2) : ℝ := if i = 0 then -x 1 else x 0

/-- Equality in the contraction bound can be tested without normalizing x. -/
theorem contraction_identity (x : Fin 2 → ℝ) (E : Arr ℝ (format (d+1))) :
    sqF (contract x E) + sqF (contract (perp x) E) =
      Complex.normSq (scalar (perp x)) * sqF E := by
  rw [sqF_head E]
  unfold sqF
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Real.norm_eq_abs, sq_abs, contract, Fin.sum_univ_two, scalar, Complex.normSq_mk,
    perp, ite_true, one_ne_zero, ite_false]
  ring

/-- At the threshold every first factor annihilates the error. This applies
even to a zero factor and to decompositions containing redundant terms. -/
theorem factor_annihilates_error (hd : 0 < d) (hs : s ≤ d) {c : ℂ}
    {Y : Arr ℝ (format (d+1))} (f : Fin s → Fin (d+1) → Fin 2 → ℝ)
    (h : ∀ a, Y a = ∑ j, ∏ i, f j i (a i))
    (he : sqF (T (d+1) c - Y) = Complex.normSq c) (k : Fin s) :
    contract (f k 0) (T (d+1) c - Y) = 0 := by
  let x := f k 0
  let E := T (d+1) c - Y
  have hkill : ∑ i, perp x i * f k 0 i = 0 := by
    simp [perp, x, Fin.sum_univ_two, mul_comm]
  obtain ⟨m, hm, hv⟩ := rank_contract_head hd f h k (perp x) hkill
  have hY : RankLE (d - 1) (contract (perp x) Y) :=
    ⟨m, hm.trans (Nat.sub_le_sub_right hs _), hv⟩
  have hl := separation hd (scalar (perp x) * c) hY
  rw [← contract_T, ← contract_sub, Complex.normSq_mul, ← he, ← contraction_identity] at hl
  have hz : sqF (contract x E) ≤ 0 := by
    change sqF (contract x E) + sqF (contract (perp x) E) ≤ sqF (contract (perp x) E) at hl
    linarith only [hl]
  funext a
  have hn : ‖contract x E a‖^2 ≤ 0 :=
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖contract x E i‖) (Finset.mem_univ a)).trans hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hn.antisymm (sq_nonneg _)))

/-- A first-axis column of the error, regarded as a functional. -/
def column (E : Arr ℝ (format (d+1))) (a : FullIdx (format d)) (i : Fin 2) : ℝ :=
  E (Fin.cons (α := fun _ => Fin 2) i a)

theorem column_annihilates (hd : 0 < d) {c : ℂ} {Y : Arr ℝ (format (d+1))}
    (hY : RankLE d Y) (he : sqF (T (d+1) c - Y) = Complex.normSq c)
    (a : FullIdx (format d)) : contract (column (T (d+1) c - Y) a) Y = 0 := by
  obtain ⟨s,hs,f,h⟩ := hY
  have hzero (j : Fin s) : ∑ i, column (T (d+1) c - Y) a i * f j 0 i = 0 := by
    have hf := congrFun (factor_annihilates_error hd hs f h he j) a
    simpa only [column, contract, Pi.zero_apply, mul_comm] using hf
  funext b
  simp only [contract, h, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum,
    Pi.zero_apply, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, hzero, zero_mul]

/-- No sum of at most d-1 real products attains the error threshold if
there are at least three axes and the complex amplitude is nonzero. -/
theorem strict_separation (hd : 3 ≤ d) {c : ℂ} (hc : c ≠ 0) {Y : Arr ℝ (format d)}
    (hY : RankLE (d - 1) Y) : Complex.normSq c < sqF (T d c - Y) := by
  cases d with
  | zero => omega
  | succ d =>
    have hp : 0 < d := by omega
    refine lt_of_le_of_ne (separation (by omega) c hY) ?_
    intro h
    let E := T (d+1) c - Y
    have hE : sqF E ≠ 0 := h.symm.trans_ne (Complex.normSq_pos.mpr hc).ne'
    rw [sqF_head] at hE
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hE
    let u := column E a
    have hu : Complex.normSq (scalar u) ≠ 0 := by
      simpa only [scalar, Complex.normSq_mk, u, column, pow_two] using ha
    have hz : contract u Y = 0 := column_annihilates hp hY h.symm a
    have hb := contract_bound u (T (d+1) c - Y)
    rw [contract_sub, hz, sub_zero, contract_T, sqF_T hp, ← h, ← Complex.normSq_mul] at hb
    have hpos := mul_pos (lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hu))
      (Complex.normSq_pos.mpr hc)
    rw [← Complex.normSq_mul] at hpos
    have hbig : 1 < (2 : ℝ) ^ (d-1) := one_lt_pow₀ (by norm_num) (by omega)
    exact hb.not_gt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hbig hpos)

end FlatteningBorderRank.RealExample
end
end
