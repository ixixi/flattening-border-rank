module

public import FlatteningBorderRank.Algebra.TriplePhase
public import FlatteningBorderRank.Algebra.GapCenter

/-! # The projection onto the exceptional slot and its first variations -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset
open scoped ComplexConjugate

variable {d : ℕ} (w : Fin 3 → ℝ) (v : Fin 3 → Fin d → Circle) (k : Fin d)

def tripleVector (j : Fin 3) : ℂ :=
  ↑(w j * tripleDot (v 2) (v j) {k}ᶜ) * (conj (v 2 k : ℂ) * (v j k : ℂ))

def tripleAngle (j : Fin 3) : ℝ :=
  ∑ i ∈ ({k} : Finset (Fin d))ᶜ, tripleSlope (v 2 i) (v j i)

theorem tripleProj_formula (h : ∀ j, tripleDot (v 2) (v j) {k}ᶜ ≠ 0)
    (S : Finset (Fin d)) (hk : k ∉ S) :
    (∑ j, tripleVector w v k j * ∏ i ∈ S, (tripleSlope (v 2 i) (v j i) : ℂ)) =
      ↑(gapCoord 1 (v 2) (weightedSum w v) S) +
      ↑(gapCoord 1 (v 2) (weightedSum w v) (insert k S)) * Complex.I := by
  let E := ({k} : Finset (Fin d))ᶜ
  have hE : S ⊆ E := fun i hi => mem_compl.mpr (by
    simp only [mem_singleton]
    rintro rfl; contradiction)
  have hf : (univ : Finset (Fin d)) = insert k E := by ext; simp [E]
  have hn : k ∉ E := by simp [E]
  rw [gapCoord_weighted, gapCoord_weighted, norm_one, div_one, div_one, Complex.ofReal_sum,
    Complex.ofReal_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  let a (i) := along (v 2 i) (v j i)
  let b (i) := across (v 2 i) (v j i)
  have hg : ∀ i ∈ E, a i ≠ 0 := prod_ne_zero_iff.mp (h j)
  have hp (T : Finset (Fin d)) (hT : ∀ i ∈ E, i ∈ T ↔ i ∈ S) :
      (∏ i, if i ∈ T then b i else a i) = (if k ∈ T then b k else a k) *
        (tripleDot (v 2) (v j) E * ∏ i ∈ S, tripleSlope (v 2 i) (v j i)) := by
    rw [hf, prod_insert hn]
    congr 1
    have he : E.filter (· ∈ S) = S := filter_mem_eq_inter |>.trans (inter_eq_right.mpr hE)
    conv => rhs; arg 2; rw [← he, prod_filter]
    rw [tripleDot, ← prod_mul_distrib]
    refine prod_congr rfl (fun i hi => ?_)
    simp only [hT _ hi]
    split
    · exact (mul_div_cancel₀ (b i) (hg i hi)).symm
    · exact (mul_one _).symm
  rw [hp S (fun _ _ => Iff.rfl), hp (insert k S) (fun i hi => by
    simp [show i ≠ k by simpa [E] using hi]), ite_eq_right hk, ite_eq_left (mem_insert_self _ _)]
  have hx : conj (v 2 k : ℂ) * (v j k : ℂ) = ↑(a k) + ↑(b k) * Complex.I := by
    apply Complex.ext <;>
      simp [a,b,along,across,dir,Complex.mul_re,Complex.mul_im]; ring
  simp only [tripleVector, hx, Complex.ofReal_mul, Complex.ofReal_prod, E]
  ring

theorem tripleCauchy (S : Finset (Fin d)) (f : Fin d → ℂ) :
    ‖∑ i ∈ S, f i‖^2 ≤ (d : ℝ) * ∑ i ∈ S, ‖f i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)) (sum_nonneg (fun _ _ => sq_nonneg _))

theorem tripleProjection (h : ∀ j, tripleDot (v 2) (v j) {k}ᶜ ≠ 0) :
    ‖∑ j, tripleVector w v k j‖^2 ≤ sqF (weightedSum w v) ∧
    ‖∑ j, tripleVector w v k j * ↑(tripleAngle v k j)‖^2 ≤ d * sqF (weightedSum w v) := by
  let E := ({k} : Finset (Fin d))ᶜ
  let F := gapCoord 1 (v 2) (weightedSum w v)
  have total : sqF (weightedSum w v) = ∑ S, F S ^ 2 := by
    rw [← rot_sqF (fun i => Circle.norm_coe (v 2 i)), sqF, ← (gapWordEquiv d).sum_comp]
    simp [F, gapCoord, gapWordEquiv]
  have bound (U : Finset (Finset (Fin d))) (hu : ∀ S ∈ U, k ∉ S) :
      (∑ S ∈ U, ‖∑ j, tripleVector w v k j * ∏ i ∈ S,
          (tripleSlope (v 2 i) (v j i) : ℂ)‖ ^ 2) ≤ sqF (weightedSum w v) := by
    have hd : Disjoint U (U.image (insert k)) := disjoint_left.mpr (by
      intro S hs ht
      obtain ⟨T,_,rfl⟩ := mem_image.mp ht
      exact hu _ hs (mem_insert_self _ _))
    have hi : Set.InjOn (insert k) (↑U : Set (Finset (Fin d))) := by
      intro S hs T ht he
      simpa [hu S hs, hu T ht] using congrArg (fun X : Finset (Fin d) => X.erase k) he
    rw [total]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (U ∪ U.image (insert k)))
      (fun _ _ _ => sq_nonneg _))
    rw [sum_union hd, sum_image hi, ← sum_add_distrib]
    refine le_of_eq (sum_congr rfl fun S hs => ?_)
    rw [tripleProj_formula w v k h S (hu S hs)]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [F, pow_two]
  constructor
  · simpa using bound {∅} (by simp)
  · simp only [tripleAngle, Complex.ofReal_sum, mul_sum]
    rw [sum_comm]
    apply (tripleCauchy E _).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    have hb := bound (E.image fun i => ({i} : Finset (Fin d))) (by
      intro S hs
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      simpa [E,ne_comm] using hi)
    rw [sum_image (by intro i _ j _ hij; simpa using hij)] at hb
    simpa using hb

end FlatteningBorderRank.RealExample
