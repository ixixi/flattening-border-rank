module

public import FlatteningBorderRank.Algebra.TripleProjection

/-! # The two free vectors and two relative angles of a limiting triangle -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset
open scoped ComplexConjugate

/-- The third vector is the negative of the sum of the two displayed ones. -/
def tripleFeasible (x y : ℂ) : Prop := ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖x+y‖ ≤ 1

def tripleV (x y : ℂ) (u v : ℝ) : ℝ := ‖x * ↑u + y * ↑v‖

def tripleS (x y : ℂ) (u v : ℝ) : ℝ :=
  ‖x * (Circle.exp u : ℂ) + y * (Circle.exp v : ℂ) - (x+y)‖

def tripleH (a : ℝ) : ℝ :=
  sInf {c | ∃ (x y : ℂ) (u v : ℝ), tripleFeasible x y ∧
    tripleV x y u v ^ 2 + 2/a * (3 - tripleS x y u v) = c}

theorem tripleS_le {x y : ℂ} (h : tripleFeasible x y) (u v : ℝ) : tripleS x y u v ≤ 3 := by
  refine (norm_sub_le _ _).trans ?_
  apply (add_le_add (norm_add_le _ _) h.2.2).trans
  simp only [norm_mul, Circle.norm_coe, mul_one]
  linarith [h.1, h.2.1]

variable {d : ℕ} {w : Fin 3 → ℝ} {v : Fin 3 → Fin d → Circle} {r : ℝ}

theorem triplePhase_sum (k : Fin d) (hw : ∀ j, |w j| ≤ 1)
    (hs : ∀ j : Fin 3, 1 - tripleDot (v 2) (v j) {k}ᶜ ^ 2 < r^2) :
    ∑ j, w j * (∏ i, (v j i : ℂ)).re ≤
    ‖∑ j, tripleVector w v k j * (Circle.exp (tripleAngle v k j) : ℂ)‖ + 24*r^2 := by
  let q := ∏ i, (v 2 i : ℂ)
  let f (j) := (w j : ℂ) * ∏ i, (v j i : ℂ)
  let g (j) := tripleVector w v k j * (Circle.exp (tripleAngle v k j) : ℂ)
  have he (j) : ‖f j - q * g j‖ ≤ 8*r^2 := by
    let E := ({k} : Finset (Fin d))ᶜ
    let R := tripleDot (v 2) (v j) E
    have h : |R| ≤ 1 := tripleDot_le _ _ _
    have ht : 1 - R^2 < r^2 := hs j
    have hc : (v 2 k : ℂ) * conj (v 2 k : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    have hi (l : Fin 3) : ∏ i, (v l i : ℂ) = (v l k : ℂ) * ∏ i ∈ E, (v l i : ℂ) := by
      simpa [E] using (prod_mul_prod_compl {k} (fun i => (v l i : ℂ))).symm
    have eq : f j - q * g j = (w j : ℂ) * (v j k : ℂ) * ((∏ i ∈ E, (v j i : ℂ)) -
        ↑R * (∏ i ∈ E, (v 2 i : ℂ)) * (Circle.exp (tripleAngle v k j) : ℂ)) := by
      dsimp only [f,q,g]
      rw [hi j, hi 2, tripleVector, Complex.ofReal_mul]
      unfold R E
      linear_combination -(w j : ℂ) * (v j k : ℂ) * ↑(tripleDot (v 2) (v j) {k}ᶜ) *
        (∏ i ∈ ({k} : Finset (Fin d))ᶜ, (v 2 i : ℂ)) * (Circle.exp (tripleAngle v k j) : ℂ) * hc
    rw [eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
    refine ((mul_le_of_le_one_left (norm_nonneg _) (hw j)).trans
      (triplePhase (v 2) (v j) E)).trans ?_
    change 8*(1-|R|) ≤ _
    nlinarith [sq_abs R, abs_nonneg R]
  have ht := (norm_sum_le _ _).trans (sum_le_sum (s := univ) (fun j _ => he j))
  rw [sum_sub_distrib, ← mul_sum] at ht
  have hn : ‖q‖ = 1 := by simp [q,norm_prod]
  have h := (norm_le_norm_sub_add (∑ j, f j) (q * ∑ j, g j)).trans
    (add_le_add ht (le_refl _))
  rw [norm_mul, hn, one_mul] at h
  have h' := (Complex.re_le_norm _).trans h
  simp only [Complex.re_sum, f, Complex.re_ofReal_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h'
  exact h'.trans_eq (by unfold g; ring)

theorem tripleExtract (hr : 0 < r) (hr' : r ≤ 1/4)
    (he : sqF (weightedSum w v) ≤ (r^6)^2) (hw : ∀ j, |w j| ≤ 1)
    (hs : 2+2*r ≤ ∑ j, |w j|) :
    ∃ (x y : ℂ) (u t : ℝ), tripleFeasible x y ∧
      tripleV x y u t ^ 2 ≤ d * sqF (weightedSum w v) ∧
      ∑ j, w j * (∏ i, (v j i : ℂ)).re ≤ tripleS x y u t + 28*r^2 := by
  obtain ⟨k,hk⟩ := tripleSlot hr hr' he hw hs
  have h := tripleProjection w v k (fun j => by
    have hj := hk j
    intro hz; rw [hz] at hj; nlinarith)
  have hg := triplePhase_sum k hw hk
  let z := tripleVector w v k
  let u := tripleAngle v k
  have h0 : ‖∑ j, z j‖ ≤ r^6 := by
    have hb := h.1.trans he
    change ‖∑ j, z j‖^2 ≤ _ at hb
    nlinarith [show 0 ≤ r^6 by positivity]
  have h1 := h.2
  have ha : u 2 = 0 := by simp [u,tripleAngle,tripleSlope,across_self]
  change ‖∑ j, z j * ↑(u j)‖^2 ≤ _ at h1
  change _ ≤ ‖∑ j, z j * (Circle.exp (u j) : ℂ)‖ + 24*r^2 at hg
  simp only [Fin.sum_univ_three, ha, Complex.ofReal_zero, mul_zero, add_zero,
    Circle.exp_zero, Circle.coe_one, mul_one] at h0 h1 hg
  let c : ℝ := (1+r^6)⁻¹
  have hc : c > 0 := by unfold c; positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [show 0 ≤ r^6 by positivity])
  have hc2 : (1+r^6)*c = 1 := mul_inv_cancel₀ (by positivity)
  have hz (j) : ‖z j‖ ≤ 1 := by
    simp only [z, tripleVector, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_conj, Circle.norm_coe, mul_one]
    exact (mul_le_of_le_one_right (abs_nonneg _) (tripleDot_le _ _ _)).trans (hw j)
  have hf : tripleFeasible (↑c * z 0) (↑c * z 1) := by
    unfold tripleFeasible
    rw [← mul_add]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    refine ⟨(mul_le_of_le_one_left (norm_nonneg _) hc1).trans (hz _),
      (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (hz _), ?_⟩
    have hu := norm_le_norm_sub_add (z 0+z 1) (-z 2)
    rw [sub_neg_eq_add, norm_neg] at hu
    exact (mul_le_mul_of_nonneg_left (show ‖z 0 + z 1‖ ≤ 1+r^6 by linarith [hz 2])
      hc.le).trans_eq (by rw [mul_comm, hc2])
  refine ⟨_,_,u 0,u 1,hf, ?_, ?_⟩
  · unfold tripleV
    rw [mul_assoc, mul_assoc _ (z 1), ← mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hc1) 2).trans h1
  · let f := z 0 * (Circle.exp (u 0) : ℂ) + z 1 * (Circle.exp (u 1) : ℂ)
    have hm : tripleS (↑c*z 0) (↑c*z 1) (u 0) (u 1) = c * ‖f - (z 0+z 1)‖ := by
      unfold tripleS
      rw [mul_assoc, mul_assoc _ (z 1), ← mul_add, ← mul_add, ← mul_sub,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    have hb := tripleS_le hf (u 0) (u 1)
    rw [hm] at hb ⊢
    have heq := congrArg (· * ‖f - (z 0+z 1)‖) hc2
    have ht : ‖f + z 2‖ ≤ ‖f-(z 0+z 1)‖ + r^6 := by
      rw [show f + z 2 = (f-(z 0+z 1)) + (z 0 + z 1 + z 2) by ring]
      exact (norm_add_le _ _).trans (add_le_add (le_refl _) h0)
    rw [Fin.sum_univ_three]
    apply hg.trans
    have hs : r^6 ≤ r^2 := pow_le_pow_of_le_one hr.le (by linarith) (by decide)
    change ‖f + z 2‖ + _ ≤ _
    linarith only [ht, heq, mul_le_mul_of_nonneg_left hb (show 0 ≤ r^6 by positivity), hs]

end FlatteningBorderRank.RealExample
