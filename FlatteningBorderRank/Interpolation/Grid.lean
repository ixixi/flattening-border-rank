module

public import FlatteningBorderRank.Algebra.Components
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Real evaluation points for complex multivariate interpolation -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open Module MvPolynomial

/-- Grid size for the component of dimension s in a space of dimension r. -/
def count (r s : ℕ) : ℕ := Nat.choose ((r - 1) + (s - 1)) (s - 1)

abbrev Low (r s : ℕ) := {α : Fin (r - 1) →₀ ℕ // α.degree < s}

variable {r s : ℕ}

/-- Pad a multi-index with a slack coordinate to get total degree exactly s-1. -/
def pad (α : Low r s) : Sym (Option (Fin (r - 1))) (s - 1) :=
  ⟨(α.val.mapDomain some + Finsupp.single none (s - 1 - α.val.degree)).toMultiset, by
    rw [Finsupp.card_toMultiset]
    change Finsupp.degree _ = _
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    have := α.property
    omega⟩

theorem pad_injective : Function.Injective (pad (r := r) (s := s)) := by
  intro α β h
  apply Subtype.ext
  ext i
  have he := congrArg (fun t => Multiset.count (some i) (Subtype.val t)) h
  simp [pad, Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.single_apply] at he
  split_ifs at he <;> omega

instance lowFinite : Finite (Low r s) := Finite.of_injective pad pad_injective
instance lowFintype : Fintype (Low r s) := Fintype.ofFinite _

theorem card_low (r s : ℕ) :
    Fintype.card (Low r s) ≤ count r s := by
  have h := Fintype.card_le_of_injective pad (pad_injective (r := r) (s := s))
  rwa [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
    show r - 1 + 1 + (s - 1) - 1 = (r - 1) + (s - 1) by omega] at h

/-- Low-degree monomials evaluated on a real tuple. -/
def values (x : Fin (r - 1) → ℝ) (α : Low r s) : ℂ :=
  α.val.prod fun i n => (x i : ℂ) ^ n

private theorem expandDual (f : Dual ℂ (Low r s → ℂ)) (v : Low r s → ℂ) :
    f v = ∑ α, f (Pi.single α 1) * v α := by
  classical
  calc
    f v = f (∑ α, Pi.single α (v α)) := by rw [Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul']
      simp

theorem values_span (r s : ℕ) :
    Submodule.span ℂ (Set.range (values (r := r) (s := s))) = ⊤ := by
  classical
  rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro f hf
  have h (x : Fin (r - 1) → ℝ) : f (values x) = 0 :=
    (Submodule.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨x,rfl⟩)
  let p : MvPolynomial (Fin (r - 1)) ℂ :=
    ∑ α : Low r s, monomial α.val (f (Pi.single α 1))
  have hp : p = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro y hy
    choose x hx using fun i => hy i (Set.mem_univ i)
    rw [← funext hx, map_zero]
    simpa only [p, map_sum, eval_monomial, values] using (expandDual f (values x)).symm.trans (h x)
  rw [Submodule.mem_bot]
  apply LinearMap.ext
  intro v
  rw [expandDual]
  refine Finset.sum_eq_zero fun α _ => ?_
  have ha : f (Pi.single α 1) = 0 := by
    have hc := congrArg (fun q : MvPolynomial (Fin (r - 1)) ℂ => q.coeff α.val) hp
    simpa [p, coeff_sum, coeff_monomial, Subtype.val_inj] using hc
  rw [ha,zero_mul]

/-- A common grid and one row of inverse evaluation for each low monomial. -/
structure Grid (r s : ℕ) (homogeneous : Bool := false) where
  U : Type
  [points : Fintype U]
  card : Fintype.card U ≤ count (if homogeneous then r - 1 else r) s
  ξ : U → Fin (r - 1) → ℝ
  A : Low r s → U → ℂ
  exact_low : ∀ α β : Low r s, (homogeneous = true → α.val.degree = β.val.degree) →
    ∑ u, A α u * values (ξ u) β = if β = α then 1 else 0

attribute [instance] Grid.points

theorem grid_exists (r s : ℕ) : Nonempty (Grid r s) := by
  classical
  obtain ⟨U, ξ, _, hspan, hind⟩ := exists_linearIndependent' ℂ (values (r := r) (s := s))
  have := hind.finite
  let _ := Fintype.ofFinite U
  have hcard : Fintype.card U ≤ count r s := by
    apply le_trans hind.fintype_card_le_finrank
    rw [finrank_pi]
    exact card_low r s
  rw [values_span] at hspan
  have he (α : Low r s) : Pi.single α 1 ∈ Submodule.span ℂ (Set.range (values (r := r) (s := s) ∘ ξ)) := by
    rw [hspan]
    exact Submodule.mem_top
  choose A hA using fun α => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (he α)
  refine ⟨⟨U, hcard, ξ, A, fun α β _ => ?_⟩⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.single_apply]
    using congrFun (hA α) β

end FlatteningBorderRank
end
end
