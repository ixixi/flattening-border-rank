module

public import FlatteningBorderRank.Interpolation.Grid
public import Mathlib.Algebra.Polynomial.Taylor

/-! # Coefficient extraction by evaluation on lines -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open MvPolynomial Filter Topology

abbrev Multi (r : ℕ) := MvPolynomial (Fin (r - 1)) ℂ

variable {r : ℕ}

/-- A linear functional supported in total degrees strictly below s. -/
structure Jet (r s : ℕ) where
  L : Multi r →ₗ[ℂ] ℂ
  vanish : ∀ β : Fin (r - 1) →₀ ℕ, s ≤ β.degree → L (monomial β 1) = 0

variable {s : ℕ}

theorem Jet.expand (w : Jet r s) (p : Multi r) :
    w.L p = ∑ α : Low r s, w.L (monomial α.val 1) * p.coeff α.val := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, AddMonoidAlgebra.coeff_add, add_apply, mul_add, Finset.sum_add_distrib]
  | monomial β b =>
    have h : w.L (monomial β b) = w.L (monomial β 1) * b := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [h]
    by_cases hβ : β.degree < s
    · let a : Low r s := ⟨β,hβ⟩
      rw [Finset.sum_eq_single a]
      · simp [a, coeff_monomial]
      · intro c _ hca
        have hne : c.val ≠ β := fun he => hca (Subtype.ext he)
        simp [coeff_monomial, hne]
      · simp
    · rw [w.vanish β (by omega), zero_mul]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : c.val ≠ β := fun he => hβ (he ▸ c.property)
      simp [coeff_monomial, hne]

/-- Restrict a polynomial to a line through the origin. -/
def line (x : Fin (r - 1) → ℝ) : Multi r →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (x i : ℂ) * Polynomial.X

private theorem line_monomial (x : Fin (r - 1) → ℝ) (β : Fin (r - 1) →₀ ℕ) (b : ℂ) :
    line (r := r) x (monomial β b) =
      Polynomial.C (b * β.prod (fun i n => (x i : ℂ) ^ n)) * Polynomial.X ^ β.degree := by
  simp only [line, aeval_monomial, Polynomial.algebraMap_apply, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, map_mul, map_prod, map_pow, mul_assoc]
  rfl

variable (g : Grid r s true)

/-- One inverse-evaluation row recovers a multivariate coefficient from
the corresponding coefficients of the restrictions to the lines. -/
theorem Grid.extract (α : Low r s) (p : Multi r) :
    p.coeff α.val = ∑ u, g.A α u * (line (r := r) (g.ξ u) p).coeff α.val.degree := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [AddMonoidAlgebra.coeff_add, add_apply, hp, hq, map_add, mul_add, Finset.sum_add_distrib]
  | monomial β b =>
    simp only [line_monomial, Polynomial.coeff_C_mul_X_pow, coeff_monomial]
    by_cases hd : α.val.degree = β.degree
    · let c : Low r s := ⟨β, hd ▸ α.property⟩
      simp only [hd, ite_true]
      calc
        _ = b * (if c = α then 1 else 0) := by
          have e : c = α ↔ α.val = β := ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩
          simp [e, mul_ite]
        _ = _ := by
          rw [← g.exact_low α c (fun _ => hd), Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
    · have he : α.val ≠ β := fun h => hd (congrArg Finsupp.degree h)
      simp [he, hd]

variable (g : Grid r s)

private theorem scaled_monomial (x : Fin (r - 1) → ℝ) (β : Fin (r - 1) →₀ ℕ) (b t : ℂ) :
    eval (fun i => t * x i) (monomial β b) =
      b * t ^ β.degree * β.prod (fun i n => (x i : ℂ) ^ n) := by
  simp only [eval_monomial, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, mul_assoc]

/-- After summing over grid points, the pole at zero is removable.
Terms of degree at least s vanish in the limit. -/
theorem Grid.coefficient_limit (α : Low r s) (p : Multi r) :
    Tendsto (fun t : ℂ => ∑ u, g.A α u / t ^ α.val.degree *
      eval (fun i => t * g.ξ u i) p) (𝓝[≠] 0) (𝓝 (p.coeff α.val)) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [AddMonoidAlgebra.coeff_add, add_apply, map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | monomial β b =>
    rw [coeff_monomial]
    let z := ∑ u, g.A α u * β.prod (fun i n => (g.ξ u i : ℂ) ^ n)
    have he (t : ℂ) : (∑ u, g.A α u / t ^ α.val.degree *
        eval (fun i => t * g.ξ u i) (monomial β b)) = b * z * (t ^ β.degree / t ^ α.val.degree) := by
      unfold z
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [scaled_monomial]
      ring
    simp_rw [he]
    by_cases hβ : β.degree < s
    · let c : Low r s := ⟨β,hβ⟩
      have hz : z = if c = α then 1 else 0 := g.exact_low α c (by simp)
      rw [hz]
      by_cases heq : α.val = β
      · have hec : c = α := Subtype.ext heq.symm
        rw [ite_eq_left hec, ite_eq_left heq, heq, mul_one]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_mem_nhdsWithin] with t ht
        rw [div_self (pow_ne_zero _ (show t ≠ 0 from ht)), mul_one]
      · have hec : c ≠ α := fun h => heq (congrArg Subtype.val h.symm)
        simp [hec, heq]
    · have hlt : α.val.degree < β.degree := α.property.trans_le (le_of_not_gt hβ)
      have heq : α.val ≠ β := fun h => hlt.ne (congrArg Finsupp.degree h)
      rw [ite_eq_right heq]
      have ht : Tendsto (fun t : ℂ => b * z * t ^ (β.degree - α.val.degree)) (𝓝[≠] 0) (𝓝 0) := by
        have hh := (tendsto_const_nhds (x := b*z)).mul
          ((tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℂ))
            (tendsto_id (α := ℂ) (x := 𝓝 0))).pow (β.degree - α.val.degree))
        simpa [zero_pow (Nat.sub_pos_of_lt hlt).ne'] using hh
      apply ht.congr'
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      rw [pow_sub₀ t (show t ≠ 0 from ht) hlt.le, div_eq_mul_inv]

def Jet.weight (w : Jet r s) (t : ℂ) (u : g.U) : ℂ :=
  ∑ α : Low r s, w.L (monomial α.val 1) * (g.A α u / t ^ α.val.degree)

/-- Each evaluation point contributes only one term, regardless of the
number of coefficients occurring in the functional. -/
theorem Jet.limit (w : Jet r s) (p : Multi r) :
    Tendsto (fun t : ℂ => ∑ u, w.weight g t u * eval (fun i => t * g.ξ u i) p)
      (𝓝[≠] 0) (𝓝 (w.L p)) := by
  rw [w.expand]
  have h := tendsto_finsetSum Finset.univ fun (α : Low r s) _ =>
    (g.coefficient_limit α p).const_mul (w.L (monomial α.val 1))
  apply h.congr'
  apply Eventually.of_forall
  intro t
  simp only [weight, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end FlatteningBorderRank
end
end
