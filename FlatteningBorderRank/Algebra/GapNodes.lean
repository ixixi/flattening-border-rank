module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The optimal centered nodes for coefficient-constrained approximation

We use descending order, so the odd-cardinality solution has the usual
cosine parametrization. The bounds and equality criterion allow any order.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

variable {k : ℕ}

/-- Derivative of the monic nodal polynomial at its j-th root. -/
def nodeDen (y : Fin k → ℝ) (j : Fin k) : ℝ :=
  ∏ l ∈ univ.erase j, (y j - y l)

theorem nodeDen_perm (y : Fin k → ℝ) (e : Equiv.Perm (Fin k)) (j : Fin k) :
    nodeDen (fun i => y (e i)) j = nodeDen y (e j) :=
  prod_equiv e (fun i => by simp) fun _ _ => rfl

theorem node_injective {y : Fin k → ℝ} (hp : ∀ j, 1 ≤ |nodeDen y j|) :
    Function.Injective y := by
  intro i j hi
  by_contra h
  have he : nodeDen y i = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨Ne.symm h, mem_univ j⟩) (sub_eq_zero.mpr hi)
  have h0 := hp i
  rw [he, abs_zero] at h0
  linarith

theorem nodeDen_ne_zero {y : Fin k → ℝ} (hi : Function.Injective y) (i : Fin k) :
    nodeDen y i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1.symm)

/-- The order can be weak in the closed constraints, since collisions are excluded. -/
def nodeSet (k : ℕ) : Set (Fin k → ℝ) :=
  {y | Antitone y ∧ ∑ j, y j = 0 ∧ ∀ j, 1 ≤ |nodeDen y j|}

theorem nodeSet_strict {y : Fin k → ℝ} (hy : y ∈ nodeSet k) : StrictAnti y :=
  hy.1.strictAnti_of_injective (node_injective hy.2.2)

theorem nodeSet_closed (k : ℕ) : IsClosed (nodeSet k) := by
  unfold nodeSet
  simp only [Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_)
  · simp only [Antitone, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (by unfold nodeDen; fun_prop)

theorem nodeSet_nonempty (hk : 2 ≤ k) : (nodeSet k).Nonempty := by
  let m := (∑ j : Fin k, (j.val : ℝ)) / (k : ℝ)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨fun j => m - j.val, fun i j h => sub_le_sub_left (by exact_mod_cast h) m, ?_, ?_⟩
  · simp [sum_sub_distrib, m]
    field_simp
    ring
  · intro i
    rw [nodeDen, abs_prod]
    apply one_le_prod₀
    intro j hj
    rw [sub_sub_sub_cancel_left]
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
    · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith : 1 ≤ -((j.val : ℝ) - i.val)) (neg_le_abs _)
    · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith : 1 ≤ (j.val : ℝ) - i.val) (le_abs_self _)

theorem nodeSet_min (hk : 2 ≤ k) :
    ∃ y ∈ nodeSet k, ∀ z ∈ nodeSet k, ∑ j, y j ^ 2 ≤ ∑ j, z j ^ 2 := by
  obtain ⟨w, hw⟩ := nodeSet_nonempty hk
  let f (y : Fin k → ℝ) := ∑ j, y j ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  let s := nodeSet k ∩ {y | f y ≤ f w}
  have hs : IsCompact s := by
    apply (isCompact_Icc (a := fun _ => -(f w + 1)) (b := fun _ => f w + 1)).of_isClosed_subset
      ((nodeSet_closed k).inter (isClosed_le hf continuous_const))
    intro y hy
    have hu (i : Fin k) : y i ^ 2 ≤ f w :=
      le_trans (single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)) hy.2
    constructor <;> intro i <;> dsimp <;> nlinarith [hu i]
  obtain ⟨y, hy, hm⟩ := hs.exists_isMinOn ⟨w, hw, show f w ≤ f w from le_rfl⟩ hf.continuousOn
  refine ⟨y, hy.1, fun z hz => ?_⟩
  rcases le_total (f z) (f w) with h | h
  · exact hm (show z ∈ s from ⟨hz, h⟩)
  · exact (show f y ≤ f w from hy.2).trans h

/-- Canonical minimizing nodes, sorted in descending order. -/
def optNodes (k : ℕ) : Fin k → ℝ :=
  if hk : 2 ≤ k then (nodeSet_min hk).choose else 0

def V (k : ℕ) : ℝ := ∑ j, optNodes k j ^ 2

theorem optNodes_mem (hk : 2 ≤ k) : optNodes k ∈ nodeSet k := by
  rw [optNodes, dite_eq_left hk]
  exact (nodeSet_min hk).choose_spec.1

theorem optNodes_center (hk : 2 ≤ k) : ∑ j, optNodes k j = 0 :=
  (optNodes_mem hk).2.1

theorem optNodes_den (hk : 2 ≤ k) (j : Fin k) : 1 ≤ |nodeDen (optNodes k) j| :=
  (optNodes_mem hk).2.2 j

theorem optNodes_sq (_hk : 2 ≤ k) : ∑ j, optNodes k j ^ 2 = V k := rfl

theorem V_pos (hk : 2 ≤ k) : 0 < V k := by
  have h := node_injective (optNodes_den hk)
  have hex : ∃ j, optNodes k j ≠ 0 := by
    by_contra! hh
    have h01 := h ((hh ⟨0, by omega⟩).trans (hh ⟨1, by omega⟩).symm)
    simp at h01
  obtain ⟨j, hj⟩ := hex
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ j, sq_pos_of_ne_zero hj⟩

theorem nodeSet_sort {y : Fin k → ℝ} (hc : ∑ j, y j = 0) (hp : ∀ j, 1 ≤ |nodeDen y j|) :
    (fun i => y (Tuple.sortDesc y i)) ∈ nodeSet k := by
  refine ⟨Tuple.antitone_sortDesc y, (Equiv.sum_comp (Tuple.sortDesc y) y).trans hc, fun j => ?_⟩
  rw [nodeDen_perm]
  exact hp _

theorem V_le (hk : 2 ≤ k) {y : Fin k → ℝ} (hc : ∑ j, y j = 0)
    (hp : ∀ j, 1 ≤ |nodeDen y j|) : V k ≤ ∑ j, y j ^ 2 := by
  rw [V, optNodes, dite_eq_left hk, ← Equiv.sum_comp (Tuple.sortDesc y) (fun j => y j ^ 2)]
  exact (nodeSet_min hk).choose_spec.2 _ (nodeSet_sort hc hp)

theorem nodeBasis_exact {y : Fin k → ℝ} (hi : Function.Injective y) {m : ℕ} (hm : m < k) (r : ℕ) :
    (∑ j, (Lagrange.basis univ y j).coeff r * y j ^ m) = if m = r then 1 else 0 := by
  have hd : (X^m : ℝ[X]).degree < ↑(univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hm
  have he := congrArg (fun p : ℝ[X] => p.coeff r)
    (Lagrange.eq_interpolate (v := y) (s := univ) hi.injOn hd)
  simpa only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_mul_C, eval_pow,
    eval_X, mul_comm, coeff_X_pow, eq_comm] using he.symm

theorem nodeBasis_top {y : Fin k → ℝ} (hi : Function.Injective y) (j : Fin k) :
    (Lagrange.basis univ y j).coeff (k-1) = (nodeDen y j)⁻¹ := by
  simpa only [leadingCoeff, Lagrange.natDegree_basis hi.injOn (mem_univ j), card_univ,
    Fintype.card_fin, nodeDen] using Lagrange.leadingCoeff_basis hi.injOn (mem_univ j)

theorem nodeMoment_lt {y : Fin k → ℝ} (hi : Function.Injective y) {m : ℕ} (hm : m < k) :
    (∑ j, (nodeDen y j)⁻¹ * y j ^ m) = if m = k - 1 then 1 else 0 := by
  simpa only [nodeBasis_top hi] using nodeBasis_exact hi hm (k-1)

/-- Divided differences of a monomial over a subset of the nodes. -/
def nodeDiff (y : Fin k → ℝ) (s : Finset (Fin k)) (m : ℕ) : ℝ :=
  ∑ j ∈ s, (∏ l ∈ s.erase j, (y j - y l))⁻¹ * y j ^ m

theorem nodeDiff_top {y : Fin k → ℝ} (hi : Function.Injective y)
    {s : Finset (Fin k)} (hs : s.Nonempty) : nodeDiff y s (s.card-1) = 1 := by
  have hd : (X^(s.card-1) : ℝ[X]).degree < ↑s.card := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hs.card_pos (by decide))
  simpa [nodeDiff, div_eq_mul_inv, mul_comm] using
    (Lagrange.coeff_eq_sum (s := s) hi.injOn hd).symm

theorem nodeDiff_insert {y : Fin k → ℝ} (hi : Function.Injective y)
    {s : Finset (Fin k)} {i : Fin k} (his : i ∉ s) (m : ℕ) :
    nodeDiff y (insert i s) (m+1) = y i * nodeDiff y (insert i s) m + nodeDiff y s m := by
  rw [← sub_eq_iff_eq_add', nodeDiff, nodeDiff, mul_sum, ← sum_sub_distrib,
    sum_insert his]
  simp only [pow_succ]
  have he (a : ℝ) : a * (y i ^ m * y i) - y i * (a * y i ^ m) = 0 := by ring
  rw [he, zero_add]
  apply sum_congr rfl
  intro j hj
  have hji : j ≠ i := ne_of_mem_of_not_mem hj his
  have hne := sub_ne_zero.mpr (hi.ne hji)
  rw [erase_insert_of_ne hji.symm, prod_insert (by simp [his]), mul_inv_rev]
  field_simp

/-- The two divided differences above the interpolation degree follow
by adjoining a node, with no coefficient extraction beyond degree k−1. -/
theorem nodeDiff_next {y : Fin k → ℝ} (hi : Function.Injective y)
    (s : Finset (Fin k)) :
    nodeDiff y s s.card = ∑ j ∈ s, y j ∧
    nodeDiff y s (s.card+1) = ((∑ j ∈ s, y j) ^ 2 + ∑ j ∈ s, y j ^ 2) / 2 := by
  induction s using Finset.induction_on with
  | empty => simp [nodeDiff]
  | @insert i s his ih =>
    have h := nodeDiff_top hi (insert_nonempty i s)
    rw [card_insert_of_notMem his, Nat.add_sub_cancel] at h
    rw [card_insert_of_notMem his, nodeDiff_insert hi his (s.card+1),
      nodeDiff_insert hi his s.card, h, ih.1, ih.2, sum_insert his, sum_insert his]
    constructor <;> ring

theorem nodeMoment_k (_hk : 2 ≤ k) {y : Fin k → ℝ} (hi : Function.Injective y)
    (hc : ∑ j, y j = 0) : (∑ j, (nodeDen y j)⁻¹ * y j ^ k) = 0 := by
  simpa only [nodeDiff, card_univ, Fintype.card_fin, nodeDen, hc] using
    (nodeDiff_next hi univ).1

theorem nodeMoment_succ (_hk : 2 ≤ k) {y : Fin k → ℝ} (hi : Function.Injective y)
    (hc : ∑ j, y j = 0) :
    (∑ j, (nodeDen y j)⁻¹ * y j ^ (k+1)) = (∑ j, y j ^ 2) / 2 := by
  simpa only [nodeDiff, card_univ, Fintype.card_fin, nodeDen, hc, zero_pow (by decide : 2 ≠ 0),
    zero_add] using (nodeDiff_next hi univ).2

theorem node_log {y : Fin k → ℝ} (hi : Function.Injective y) (i : Fin k) :
    Real.log |nodeDen y i| = ∑ j ∈ univ.erase i, Real.log |y i - y j| := by
  rw [nodeDen, abs_prod, Real.log_prod]
  exact fun _ hj => abs_ne_zero.mpr (sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1.symm))

theorem nodeSet_convex (k : ℕ) : Convex ℝ (nodeSet k) := by
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz (i : Fin k) : z i = a * x i + b * y i := rfl
  have hxa := nodeSet_strict hx
  have hya := nodeSet_strict hy
  have hza : StrictAnti z := by
    intro i j hij
    rw [hz, hz]
    rcases ha.eq_or_lt with ha' | ha'
    · have hb' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hxa hij).le ha)
        (mul_lt_mul_of_pos_left (hya hij) hb')
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hxa hij) ha')
        (mul_le_mul_of_nonneg_left (hya hij).le hb)
  refine ⟨hza.antitone, ?_, fun i => ?_⟩
  · change ∑ j, z j = 0
    simp only [hz, sum_add_distrib, ← mul_sum, hx.2.1, hy.2.1, mul_zero, add_zero]
  apply (Real.log_nonneg_iff (abs_pos.mpr (nodeDen_ne_zero hza.injective i))).mp
  change 0 ≤ Real.log |nodeDen z i|
  have h1 := mul_nonneg ha (Real.log_nonneg (hx.2.2 i))
  have h2 := mul_nonneg hb (Real.log_nonneg (hy.2.2 i))
  refine (add_nonneg h1 h2).trans ?_
  rw [node_log hza.injective, node_log hxa.injective, node_log hya.injective, mul_sum,
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hne := (mem_erase.mp hj).1
  have he : |z i - z j| = a * |x i - x j| + b * |y i - y j| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg (sub_neg.mpr (hza h)), abs_of_neg (sub_neg.mpr (hxa h)),
        abs_of_neg (sub_neg.mpr (hya h)), hz, hz]
      ring
    · rw [abs_of_pos (sub_pos.mpr (hza h)), abs_of_pos (sub_pos.mpr (hxa h)),
        abs_of_pos (sub_pos.mpr (hya h)), hz, hz]
      ring
  rw [he]
  exact strictConcaveOn_log_Ioi.concaveOn.2
    (abs_pos.mpr (sub_ne_zero.mpr (hxa.injective.ne hne.symm)))
    (abs_pos.mpr (sub_ne_zero.mpr (hya.injective.ne hne.symm))) ha hb hab

theorem optNodes_unique (hk : 2 ≤ k) {y : Fin k → ℝ} (hy : y ∈ nodeSet k)
    (he : ∑ j, y j ^ 2 = V k) : y = optNodes k := by
  let z := (1/2 : ℝ) • y + (1/2 : ℝ) • optNodes k
  have hz : z ∈ nodeSet k :=
    nodeSet_convex k hy (optNodes_mem hk) (by norm_num) (by norm_num) (by norm_num)
  have hmin := V_le hk hz.2.1 hz.2.2
  have hid : (∑ j, (y j - optNodes k j) ^ 2) =
      2 * (∑ j, y j ^ 2) + 2 * (∑ j, optNodes k j ^ 2) - 4 * ∑ j, z j ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [he, optNodes_sq hk] at hid
  have hzero : ∑ j, (y j - optNodes k j) ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ j, (y j - optNodes k j) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero i (mem_univ i)))

theorem optNodes_perm (hk : 2 ≤ k) {y : Fin k → ℝ} (hc : ∑ j, y j = 0)
    (hp : ∀ j, 1 ≤ |nodeDen y j|) (he : ∑ j, y j ^ 2 = V k) :
    ∃ e : Equiv.Perm (Fin k), ∀ j, y j = optNodes k (e j) := by
  have h := optNodes_unique hk (nodeSet_sort hc hp)
    ((Equiv.sum_comp (Tuple.sortDesc y) (fun i => y i ^ 2)).trans he)
  refine ⟨(Tuple.sortDesc y).symm, fun j => ?_⟩
  simpa using congrFun h ((Tuple.sortDesc y).symm j)

theorem optNodes_symm (hk : 2 ≤ k) (j : Fin k) : optNodes k j.rev = -optNodes k j := by
  let y := optNodes k
  have hy := optNodes_mem hk
  have h : (fun i => -y i.rev) = optNodes k := by
    apply optNodes_unique hk
    · refine ⟨fun i j hij => neg_le_neg (hy.1 (Fin.rev_le_rev.mpr hij)), ?_, fun i => ?_⟩
      · rw [sum_neg_distrib]
        change -(∑ j, y (Fin.revPerm j)) = 0
        rw [Equiv.sum_comp, optNodes_center hk, neg_zero]
      · have he : |nodeDen (fun j => -y j.rev) i| =
            |nodeDen (fun j => y (Fin.revPerm j)) i| := by
          simp only [nodeDen, abs_prod, neg_sub_neg, Fin.revPerm_apply]
          exact prod_congr rfl fun _ _ => abs_sub_comm _ _
        rw [he, nodeDen_perm]
        exact optNodes_den hk _
    · simp only [neg_sq]
      exact Equiv.sum_comp Fin.revPerm (fun i => y i ^ 2)
  exact neg_eq_iff_eq_neg.mp (congrFun h j)

end FlatteningBorderRank.RealExample
