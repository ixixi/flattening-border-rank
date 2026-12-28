module

public import FlatteningBorderRank.Algebra.CapClassification

/-! # Two lists of nodes with the same first 2k−1 moments -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology Polynomial

variable {k : ℕ} {b x y : Fin k → ℝ}

/-- The prescribed old weights times the nodal derivatives in the combined list. -/
def capNodeMap (b x y : Fin k → ℝ) (i : Fin k) : ℝ :=
  b i * nodeDen x i * ∏ j, (x i - y j)

theorem capNodeMap_zero (b x : Fin k → ℝ) : capNodeMap b x x = 0 := by
  funext i
  rw [capNodeMap, prod_eq_zero (f := fun j => x i - x j) (mem_univ i) (sub_self _), mul_zero]
  rfl

theorem capNodeMap_analytic (b x : Fin k → ℝ) : AnalyticAt ℝ (capNodeMap b x) x := by
  apply AnalyticAt.pi
  intro i
  have h := univ.analyticAt_prod (𝕜 := ℝ) (c := x)
    (f := fun (j : Fin k) (y : Fin k → ℝ) => x i - y j) fun j _ =>
    analyticAt_const.sub ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k => ℝ) j).analyticAt _)
  have h' : AnalyticAt ℝ (fun y : Fin k → ℝ => ∏ j, (x i - y j)) x := by
    rwa [show (∏ n, fun y : Fin k → ℝ => x i - y n) =
      (fun y : Fin k → ℝ => ∏ j, (x i - y j)) by ext; simp] at h
  exact analyticAt_const.mul h'

theorem capNodeMap_deriv (b x v : Fin k → ℝ) (i : Fin k) :
    fderiv ℝ (capNodeMap b x) x v i = -(b i * nodeDen x i ^ 2) * v i := by
  let f (y : Fin k → ℝ) := b i * nodeDen x i * ∏ j ∈ univ.erase i, (x i - y j)
  let P : (Fin k → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h : (fun y => capNodeMap b x y i) = fun y => f y * (x i - P y) := by
    funext y
    simp only [capNodeMap, f, P, ContinuousLinearMap.proj_apply, mul_assoc,
      prod_erase_mul _ _ (mem_univ i)]
  have hf : DifferentiableAt ℝ f x := by unfold f; fun_prop
  have hg : DifferentiableAt ℝ (fun y => x i - P y) x := by fun_prop
  have he := DFunLike.congr_fun
    (fderiv_apply (capNodeMap_analytic b x).differentiableAt i) v
  rw [h, fderiv_fun_mul hf hg, fderiv_const_sub, P.fderiv] at he
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    P, sub_self, zero_smul, add_zero] at he
  rw [← he]
  change f x * (-v i) = _
  unfold f nodeDen
  ring

/-- Vary all the new nodes simultaneously. The entire diagonal of the Jacobian
is nonzero even when the weights have mixed signs. -/
theorem capMovingNodes (hb : ∀ i, b i ≠ 0) (hx : Function.Injective x) :
    ∃ y : ℝ → Fin k → ℝ, AnalyticAt ℝ y 0 ∧ y 0 = x ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), capNodeMap b x (y t) = (fun _ => t) ∧ Function.Injective (y t) := by
  obtain ⟨g,ha,hg,he⟩ := CapOpt.rightInverse rfl (capNodeMap_analytic b x) (by
    intro v hv
    funext i
    have h := capNodeMap_deriv b x v i
    rw [hv, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero (hb i) (pow_ne_zero _ (nodeDen_ne_zero hx i)))))
  rw [capNodeMap_zero] at ha hg he
  let D (t : ℝ) (_ : Fin k) := t
  have hd : AnalyticAt ℝ D 0 := AnalyticAt.pi fun _ => analyticAt_id
  have hy := ha.comp_of_eq hd (show D 0 = 0 by rfl)
  refine ⟨g ∘ D, hy, hg, ?_⟩
  have ht : Tendsto (g ∘ D) (𝓝 0) (𝓝 x) := hg ▸ hy.continuousAt.tendsto
  exact ((show Tendsto D (𝓝 0) (𝓝 0) from hd.continuousAt).eventually he).and
    (ht.eventually (cap_injective_nhds hx))

/-- A form of the new weights that is regular at the original list. -/
def capNodeWeight (b x y : Fin k → ℝ) (i : Fin k) : ℝ :=
  (b i * nodeDen x i * ∏ j ∈ univ.erase i, (x i - y j)) /
    (nodeDen y i * ∏ j ∈ univ.erase i, (y i - x j))

theorem capNodeWeight_self (b : Fin k → ℝ) (hx : Function.Injective x) :
    capNodeWeight b x x = b := by
  funext i
  have h := nodeDen_ne_zero hx i
  change b i * nodeDen x i * nodeDen x i / (nodeDen x i * nodeDen x i) = _
  field_simp

theorem capNodeWeight_cont (b : Fin k → ℝ) (hx : Function.Injective x) :
    ContinuousAt (capNodeWeight b x) x := by
  apply continuousAt_pi.mpr
  intro i
  unfold capNodeWeight
  refine ContinuousAt.div ?_ ?_ (mul_ne_zero (nodeDen_ne_zero hx i) (nodeDen_ne_zero hx i))
  · apply Continuous.continuousAt
    fun_prop
  · apply Continuous.continuousAt
    unfold nodeDen
    fun_prop

theorem capNodeMap_swap (b x y : Fin k → ℝ) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (i : Fin k) :
    capNodeMap (capNodeWeight b x y) y x i = -capNodeMap b x y i := by
  have hd := nodeDen_ne_zero hy i
  have hp : ∏ j ∈ univ.erase i, (y i - x j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hxy j i).symm
  rw [capNodeMap, capNodeMap, capNodeWeight,
    ← prod_erase_mul _ (fun j => y i - x j) (mem_univ i),
    ← prod_erase_mul _ (fun j => x i - y j) (mem_univ i)]
  field_simp
  ring

/-- The coefficient of degree 2k−1 in Lagrange interpolation on the union. -/
theorem capNodeMap_moment {t : ℝ} (ht : t ≠ 0) (hx : Function.Injective x)
    (hy : Function.Injective y) (he : capNodeMap b x y = fun _ => t)
    {m : ℕ} (hm : m+1 < 2*k) :
    (∑ i, b i * x i ^ m) = ∑ i, capNodeWeight b x y i * y i ^ m := by
  have hxy (i j) : x i ≠ y j := by
    intro hij
    apply ht
    rw [← show capNodeMap b x y i = t from congrFun he i, capNodeMap,
      prod_eq_zero (f := fun a => x i - y a) (mem_univ j) (sub_eq_zero.mpr hij), mul_zero]
  let z := Sum.elim x y
  have hi : Function.Injective z := hx.sumElim hy hxy
  have hd : (X^m : ℝ[X]).degree < ↑(univ : Finset (Fin k ⊕ Fin k)).card := by
    rw [degree_X_pow, card_univ, Fintype.card_sum, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (show m < k+k by omega)
  have hh := Lagrange.coeff_eq_sum (s := univ) hi.injOn hd
  let D (a) := ∏ j ∈ univ.erase a, (z a - z j)
  have hn a : D a ≠ 0 := prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1.symm)
  have hd' (a) : D a = ∏ j, if j ≠ a then z a - z j else 1 := by
    rw [← prod_filter, show (univ.filter fun j => j ≠ a) = univ.erase a by ext; simp]
  have h₁ (i) : b i * D (.inl i) = t := by
    rw [hd', Fintype.prod_sum_type]
    simp only [Sum.inl.injEq, ne_eq, reduceCtorEq, not_false_eq_true, ite_true, z, Sum.elim_inl,
      Sum.elim_inr, ← prod_filter, show (univ.filter fun j => j ≠ i) = univ.erase i by ext; simp,
      ← mul_assoc]
    exact congrFun he i
  have h₂ (i) : capNodeWeight b x y i * D (.inr i) = -t := by
    rw [hd', Fintype.prod_sum_type, mul_comm (∏ a, _) (∏ a, _)]
    simp only [Sum.inr.injEq, ne_eq, reduceCtorEq, not_false_eq_true, ite_true, z, Sum.elim_inl,
      Sum.elim_inr, ← prod_filter, show (univ.filter fun j => j ≠ i) = univ.erase i by ext; simp,
      ← mul_assoc]
    exact (capNodeMap_swap b x y hy hxy i).trans (congrArg Neg.neg (congrFun he i))
  rw [card_univ, Fintype.card_sum, Fintype.card_fin, coeff_X_pow, ite_eq_right (by omega)] at hh
  simp only [eval_pow, eval_X] at hh
  change 0 = ∑ i, z i ^ m / D i at hh
  rw [Fintype.sum_sum_type] at hh
  have ha (i) : t * (z (.inl i) ^ m / D (.inl i)) = b i * x i ^ m := by
    rw [← h₁ i, mul_assoc, mul_div_cancel₀ _ (hn _)]
    rfl
  have hc (i) : t * (z (.inr i) ^ m / D (.inr i)) = -(capNodeWeight b x y i * y i ^ m) := by
    rw [← neg_neg t, ← h₂ i, neg_mul, mul_assoc, mul_div_cancel₀ _ (hn _)]
    rfl
  have hf := congrArg (t * ·) hh
  simp only [mul_zero, mul_add, mul_sum, ha, hc, sum_neg_distrib, ← sub_eq_add_neg] at hf
  exact sub_eq_zero.mp hf.symm

end FlatteningBorderRank.RealExample
end
end
