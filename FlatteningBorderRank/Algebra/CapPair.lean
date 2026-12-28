module

public import FlatteningBorderRank.Algebra.CapAngles

/-! # From arbitrary pairs of products to pairs of powers -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Real
open scoped ComplexConjugate

variable {d : ℕ} {c : ℂ} {A : ℝ}

/-- Squared length of the combined phase vector. -/
def pairPhase (d : ℕ) (a b θ : ℝ) : ℝ := a^2 + b^2 - 2*a*b*cos (d*θ)

/-- Squared error minus the squared norm of the target. -/
def pairCost (d : ℕ) (C a b θ : ℝ) : ℝ :=
  a^2 + b^2 - 2*a*b*cos θ ^ d - 2*C*√(pairPhase d a b θ)

theorem pairError (c : ℂ) (w : Fin 2 → ℝ) (v : Fin 2 → Fin d → Circle) :
    sqF (T d c - weightedSum w v) = sqF (T d c) + (w 0 ^ 2 + w 1 ^ 2 +
      2*w 0*w 1*(∏ i, along (v 0 i) (v 1 i)) -
      2*(c * (↑(w 0) * (∏ i, (v 0 i : ℂ)) + ↑(w 1) * ∏ i, (v 1 i : ℂ))).re) := by
  rw [show T d c - weightedSum w v =
      T d c - w 0 • capAtom (v 0) - w 1 • capAtom (v 1) by
        funext a; simp [weightedSum, Fin.sum_univ_two, capAtom, sub_add_eq_sub_sub],
    capAtom_error, capAtom_error, capCorr_sub, capCorr_atom, capCorr_target, capCorr_target,
    mul_add c, mul_left_comm c (↑(w 0)), mul_left_comm c (↑(w 1)),
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem pairLower (hd : 2 ≤ d) (c : ℂ) (w : Fin 2 → ℝ) (v : Fin 2 → Fin d → Circle) :
    ∃ θ, 0 ≤ θ ∧ d*θ ≤ π ∧ sqF (T d c) + pairCost d ‖c‖ |w 0| |w 1| θ ≤
      sqF (T d c - weightedSum w v) := by
  let p := fun j => ∏ i, (v j i : ℂ)
  let z := fun i => v 0 i * (v 1 i)⁻¹
  have hp (j) : Complex.normSq (p j) = 1 := by simp [p, map_prod, Circle.normSq_coe]
  have hz : (∏ i, (z i : ℂ)) = p 0 * conj (p 1) := by
    simp only [z, Circle.coe_mul, Circle.coe_inv_eq_conj, prod_mul_distrib, p, map_prod]
  have hr (i) : (z i : ℂ).re = along (v 0 i) (v 1 i) := by
    simp [z, Circle.coe_mul, Complex.mul_re, along, dir]
  obtain ⟨θ,h₀,h₁,h₂,h₃⟩ := capCos_signed hd z (w 0) (w 1)
  rw [hz] at h₂
  simp only [hr] at h₃
  let q := ↑(w 0) * p 0 + ↑(w 1) * p 1
  have he : pairPhase d |w 0| |w 1| θ = Complex.normSq q := by
    rw [pairPhase, sq_abs, sq_abs, show q = _ from rfl, Complex.normSq_add,
      Complex.normSq_mul, Complex.normSq_mul, hp, hp, Complex.normSq_ofReal,
      Complex.normSq_ofReal, map_mul, Complex.conj_ofReal,
      show ↑(w 0)*p 0*(↑(w 1)*conj (p 1)) = ↑(w 0*w 1)*(p 0*conj (p 1)) by
        push_cast; ring, Complex.re_ofReal_mul, h₂]
    ring
  have hq : (c*q).re ≤ ‖c‖ * ‖q‖ :=
    (Complex.re_le_norm _).trans_eq (norm_mul c q)
  refine ⟨θ,h₀,h₁,?_⟩
  rw [pairError, pairCost, he, Complex.normSq_eq_norm_sq, sqrt_sq (norm_nonneg _), sq_abs, sq_abs]
  dsimp [q,p] at hq
  linarith only [h₃,hq]

/-- The two powers realizing the cost have the prescribed relative phase. -/
theorem pairReach_witness (hd : 0 < d) (c : ℂ) (a b θ : ℝ) :
    ∃ z : Fin 2 → Circle, z 1 = Circle.exp θ * z 0 ∧ along (z 0) (z 1) = cos θ ∧
      sqF (T d c - weightedSum ![a,-b] (fun j _ => z j)) =
        sqF (T d c) + pairCost d ‖c‖ a b θ := by
  let r := Circle.exp θ
  have hr : (r : ℂ).re = cos θ := Complex.exp_ofReal_mul_I_re θ
  have ht : ((r : ℂ)^d).re = cos (d*θ) := by
    rw [← Circle.coe_pow, ← Circle.exp_natCast_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  let q := (a : ℂ) - b*(r : ℂ)^d
  have he : pairPhase d a b θ = Complex.normSq q := by
    rw [pairPhase, show q = _ from rfl, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, map_pow, Circle.normSq_coe, one_pow,
      Complex.re_ofReal_mul, Complex.conj_re, Complex.re_ofReal_mul, ht]
    ring
  have hex : ∃ u : Circle, (c*q*(u : ℂ)^d).re = ‖c*q‖ := by
    by_cases h : c*q = 0
    · exact ⟨1, by simp [h]⟩
    let t : Circle := ⟨↑‖c*q‖ / (c*q), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)])⟩
    obtain ⟨u,hu⟩ := circle_pow_surjective hd t
    change u ^ d = t at hu
    exact ⟨u, by rw [← Circle.coe_pow, hu, show (t : ℂ) = _ from rfl, mul_div_cancel₀ _ h,
      Complex.ofReal_re]⟩
  obtain ⟨u,hu⟩ := hex
  have hv : along u (r*u) = cos θ := by
    rw [← hr]
    have h := dir_unit u
    simp [dir] at h
    simp [along, dir, Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    linear_combination (r : ℂ).re * h
  refine ⟨![u,r*u],rfl,hv,?_⟩
  rw [pairError, pairCost, he, Complex.normSq_eq_norm_sq, sqrt_sq (norm_nonneg _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv, prod_const, card_univ, Fintype.card_fin,
    Circle.coe_mul, mul_pow, Complex.ofReal_neg]
  rw [show c * (↑a*(u : ℂ)^d + -↑b*((r : ℂ)^d*(u : ℂ)^d)) = c*q*(u : ℂ)^d by
    unfold q; ring, hu, norm_mul]
  ring

theorem pairReach (hd : 0 < d) (c : ℂ) (a b θ : ℝ) :
    ∃ z : Fin 2 → Circle,
      sqF (T d c - weightedSum ![a,-b] (fun j _ => z j)) =
        sqF (T d c) + pairCost d ‖c‖ a b θ := by
  obtain ⟨z,_,_,hz⟩ := pairReach_witness hd c a b θ
  exact ⟨z,hz⟩

theorem pairUpper (hd : 0 < d) (hA : 0 ≤ A) (c : ℂ) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 (A * ‖c‖)) (hb : b ∈ Set.Icc 0 (A * ‖c‖)) (θ : ℝ) :
    symGap d 2 c A ≤ (sqF (T d c) + pairCost d ‖c‖ a b θ) / Complex.normSq c - binTail d 2 := by
  obtain ⟨z,hz⟩ := pairReach hd c a b θ
  refine (symGap_min d 2 c hA).2 ⟨![a,-b],z,?_,?_⟩
  · intro j
    fin_cases j
    · simpa [abs_of_nonneg ha.1] using ha.2
    · simpa [abs_of_nonneg hb.1] using hb.2
  · rw [gapError, hz]

theorem pairMinimum (hd : 2 ≤ d) (hc : c ≠ 0) (hA : 0 ≤ A)
    {w : Fin 2 → ℝ} {v : Fin 2 → Fin d → Circle}
    (hw : ∀ j, |w j| ≤ A * ‖c‖) (he : gapError c 2 (weightedSum w v) = gap d 2 c A) :
    ∃ θ, 0 ≤ θ ∧ d*θ ≤ π ∧
      gap d 2 c A = (sqF (T d c) + pairCost d ‖c‖ |w 0| |w 1| θ) / Complex.normSq c -
        binTail d 2 ∧
      ∀ a ∈ Set.Icc 0 (A * ‖c‖), ∀ b ∈ Set.Icc 0 (A * ‖c‖), ∀ x : ℝ,
        pairCost d ‖c‖ |w 0| |w 1| θ ≤ pairCost d ‖c‖ a b x := by
  obtain ⟨θ,h₀,h₁,hl⟩ := pairLower hd c w v
  have h := gap_le_symGap d 2 c hA
  have ht := Complex.normSq_pos.mpr hc
  have hg : (sqF (T d c) + pairCost d ‖c‖ |w 0| |w 1| θ) / Complex.normSq c -
      binTail d 2 ≤ gap d 2 c A := by
    rw [← he, gapError]
    rw [sub_le_sub_iff_right]; exact div_le_div_of_nonneg_right hl ht.le
  have hu := pairUpper (by omega : 0 < d) hA c ⟨abs_nonneg _,hw 0⟩ ⟨abs_nonneg _,hw 1⟩ θ
  refine ⟨θ,h₀,h₁, le_antisymm (h.trans hu) hg, ?_⟩
  intro a ha b hb x
  have hx := hg.trans (h.trans (pairUpper (by omega : 0 < d) hA c ha hb x))
  rwa [sub_le_sub_iff_right, div_le_div_iff_of_pos_right ht, add_le_add_iff_left] at hx

theorem gap_pair_symmetry (hd : 2 ≤ d) (hc : c ≠ 0) (hA : 0 ≤ A) :
    gap d 2 c A = symGap d 2 c A := by
  obtain ⟨w,v,hw,he⟩ := gap_attained d 2 c hA
  obtain ⟨θ,_,_,hg,_⟩ := pairMinimum hd hc hA hw he
  refine le_antisymm (gap_le_symGap _ _ _ hA) ?_
  rw [hg]
  exact pairUpper (by omega) hA c ⟨abs_nonneg _,hw 0⟩ ⟨abs_nonneg _,hw 1⟩ θ

end FlatteningBorderRank.RealExample
end
end
