module

public import FlatteningBorderRank.Algebra.PronyLocal
public import FlatteningBorderRank.Algebra.TripleDecompose

/-! # Local free coordinates for all representations by powers -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d k : ℕ} {q : Fin d → Circle}

abbrev PronyParam (d k : ℕ) := Fin (2*k-d-1) → ℝ

def pronyTail (d : ℕ) (p : PronyData k) (j : Fin (2*k-d-1)) : ℝ :=
  pronyMap k p ⟨d+1+j.val,by omega⟩

def pronyInsert (d : ℕ) (p : PronyData k) (t : PronyParam d k) (j : Fin (2*k)) : ℝ :=
  if h : j.val ≤ d then pronyMap k p j else t ⟨j.val-(d+1),by omega⟩

theorem pronyInsert_analytic (d : ℕ) (p : PronyData k) (t : PronyParam d k) :
    AnalyticAt ℝ (pronyInsert d p) t := by
  apply AnalyticAt.pi
  intro j
  by_cases h : j.val ≤ d
  · simp only [pronyInsert,h,dite_true]
    exact analyticAt_const
  · simp only [pronyInsert,h,dite_false]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2*k-d-1) => ℝ)
      ⟨j.val-(d+1),by omega⟩).analyticAt _

theorem pronyTail_analytic (d : ℕ) (p : PronyData k) :
    AnalyticAt ℝ (pronyTail d) p :=
  AnalyticAt.pi fun j => ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (2*k) => ℝ) ⟨d+1+j.val,by omega⟩).analyticAt _).comp (pronyMap_analytic p)

theorem pronyInsert_eq (d : ℕ) (p u : PronyData k)
    (h : ∀ j : Fin (2*k), j.val ≤ d → pronyMap k u j = pronyMap k p j) :
    pronyInsert d p (pronyTail d u) = pronyMap k u := by
  funext j
  unfold pronyInsert
  split
  · exact (h j (by assumption)).symm
  unfold pronyTail; congr 1
  exact Fin.ext (by dsimp; omega)

theorem pronyTail_eq (d : ℕ) (p u : PronyData k) (t : PronyParam d k)
    (h : pronyMap k u = pronyInsert d p t) : pronyTail d u = t := by
  funext j
  rw [pronyTail,h,pronyInsert,dite_eq_right (by dsimp; omega)]
  congr 1
  exact Fin.ext (by dsimp; omega)

def pronySum (q : Fin d → Circle) (p : PronyData k) : Arr ℝ (format d) :=
  weightedSum (capPowWeight d p.1 p.2) (fun j i => q i * capRay (p.2 j))

theorem pronySum_eq (hd : d < 2*k) (q : Fin d → Circle) (p u : PronyData k) :
    pronySum q u = pronySum q p ↔
      ∀ j : Fin (2*k), j.val ≤ d → pronyMap k u j = pronyMap k p j := by
  have he (v : PronyData k) : pronySum q v = capRotate q
      (weightedSum (capPowWeight d v.1 v.2) (fun j (_ : Fin d) => capRay (v.2 j))) :=
    (capRotate_weighted _ _ _).symm
  have hi : Function.Injective (capRotate q) := rot_inj fun _ => Circle.norm_coe _
  rw [he,he,hi.eq_iff]
  constructor
  · intro h j hj
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq
      (show j.val ≤ (univ : Finset (Fin d)).card by simpa using hj)
    have := congrFun h (gapWord S)
    rw [capPowWeight_entry, capPowWeight_entry,gapWord_weight,hs] at this
    exact this
  · intro h
    funext a
    rw [capPowWeight_entry,capPowWeight_entry]
    exact h ⟨weight a,(weight_le a).trans_lt hd⟩ (weight_le a)

theorem pronyMap_equiv (hd : 0 < d) {p u : PronyData k}
    (he : CapEquivalent (capPowWeight d u.1 u.2) (fun j i => q i * capRay (u.2 j))
      (capPowWeight d p.1 p.2) (fun j i => q i * capRay (p.2 j))) :
    pronyMap k u = pronyMap k p := by
  obtain ⟨e,ε,hε,hv,hw⟩ := he
  have hx (j) : u.2 (e j) = p.2 j := by
    let i : Fin d := ⟨0,hd⟩
    apply capRay_square (q i)
    apply Circle.coe_injective
    have ha : (ε j i : ℂ)^2 = 1 := by
      rw [← Complex.ofReal_pow, ← sq_abs, hε, one_pow, Complex.ofReal_one]
    rw [Circle.coe_pow, Circle.coe_pow, hv j i, mul_pow, ha, one_mul]
  have hs (j i) : ε j i = 1 := by
    have h := hv j i
    simp only [hx] at h
    have ht := Circle.coe_ne_zero (q i * capRay (p.2 j))
    exact Complex.ofReal_eq_one.mp (mul_right_cancel₀ ht (h.symm.trans (one_mul _).symm))
  have hb (j) : u.1 (e j) = p.1 j := by
    have h := hw j
    simp only [hs,prod_const_one,mul_one,capPowWeight,hx] at h
    exact mul_right_cancel₀ (by positivity) h
  funext m
  rw [pronyMap,pronyMap,← Equiv.sum_comp e (fun j => u.1 j * u.2 j ^ m.val)]
  simp only [hb,hx]

/-- An analytic local chart with inverse given by the remaining moments. -/
theorem pronyChart (hd : d < 2*k) (q : Fin d → Circle) (p : PronyData k)
    (hp : ∀ j, p.1 j ≠ 0) (hx : Function.Injective p.2) :
    ∃ g : PronyParam d k → PronyData k,
      AnalyticAt ℝ g (pronyTail d p) ∧ g (pronyTail d p) = p ∧
      (∀ᶠ t in 𝓝 (pronyTail d p), pronySum q (g t) = pronySum q p ∧ pronyTail d (g t) = t) ∧
      ∀ᶠ u in 𝓝 p, pronySum q u = pronySum q p → g (pronyTail d u) = u := by
  obtain ⟨f,hf,h₀,h₁,h₂⟩ := pronyMap_inverse p hp hx
  have he := pronyInsert_eq d p p (fun _ _ => rfl)
  have hi := pronyInsert_analytic d p (pronyTail d p)
  refine ⟨f ∘ pronyInsert d p, hf.comp_of_eq hi he, by simp only [Function.comp_apply,he,h₀],?_,?_⟩
  · have ht := hi.continuousAt.tendsto
    rw [he] at ht
    filter_upwards [ht.eventually h₁] with t h
    refine ⟨(pronySum_eq hd q p _).mpr ?_,pronyTail_eq d p _ t h⟩
    intro j hj
    simp [h,pronyInsert,hj]
  · filter_upwards [h₂] with u hu he'
    exact (congrArg f (pronyInsert_eq d p u ((pronySum_eq hd q p u).mp he'))).trans hu

end FlatteningBorderRank.RealExample
