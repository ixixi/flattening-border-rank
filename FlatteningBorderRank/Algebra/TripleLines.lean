module

public import FlatteningBorderRank.Algebra.CapManyUnique
public import FlatteningBorderRank.Algebra.BinaryForm

/-! # Symmetric outputs and separation by tests away from two slots -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d k : ℕ} {v : Fin k → Fin d → Circle} {w : Fin k → ℝ}

/-- The prescribed tests may coincide in a slot when the lines there coincide. -/
theorem tripleSeparate (hs : Symmetric (weightedSum w v)) {t : Fin k} (hw : w t ≠ 0)
    {i j : Fin d} (z : Fin d → Circle) (ht : ∀ m, (v t m)^2 ≠ (z m)^2)
    (hp : ∀ s, s ≠ t → ∃ m, m ≠ i ∧ m ≠ j ∧ (v s m)^2 = (z m)^2) :
    (v t i)^2 = (v t j)^2 := by
  by_contra h
  let p := Equiv.swap i j
  let u (m : Fin d) := if m = i then v t j else z m
  have h₁ : (∏ m, across (u m) (v t m)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro m _
    apply mt (pairTest_zero _ _).mp
    by_cases hm : m = i
    · simpa [hm,u] using h
    · simpa [u,hm] using ht m
  have h₂ (s) (hst : s ≠ t) : ∃ m, p m = m ∧ across (u m) (v s m) = 0 := by
    obtain ⟨m,hmi,hmj,he⟩ := hp s hst
    exact ⟨m,Equiv.swap_apply_of_ne_of_ne hmi hmj,(pairTest_zero _ _).mpr (by simpa [u,hmi])⟩
  have h₃ (s) : (∏ m, across (u m) (v s (p m))) = 0 := by
    by_cases hst : s = t
    · exact prod_eq_zero (mem_univ i) (by simp [u,p,hst,across_self])
    obtain ⟨m,he,hz⟩ := h₂ s hst
    exact prod_eq_zero (mem_univ m) (by rw [he,hz])
  have hh := hs p
  rw [weighted_reorder] at hh
  have he := congrArg (pairTest u) hh
  simp only [manyTest_value,h₃,mul_zero,sum_const_zero] at he
  rw [sum_eq_single_of_mem t (mem_univ _) (fun s _ hst => by
    obtain ⟨m,_,hz⟩ := h₂ s hst
    rw [prod_eq_zero (mem_univ m) hz,mul_zero])] at he
  exact mul_ne_zero hw h₁ he.symm

theorem tripleAvoid (u : Circle) : ∃ z : Circle, u^2 ≠ z^2 := by
  let q : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  refine ⟨q*u,?_⟩
  rw [mul_pow]
  intro h
  have he : q^2 = 1 := mul_right_cancel (h.symm.trans (one_mul _).symm)
  have hm := congrArg (fun x : Circle => (x : ℂ)) he
  rw [Circle.coe_pow,show (q : ℂ) = Complex.I from rfl,Complex.I_sq,Circle.coe_one] at hm
  norm_num at hm

theorem triplePowerLines (hs : Symmetric (weightedSum w v)) {t : Fin k} (hw : w t ≠ 0)
    {i j : Fin d} (f : {s : Fin k // s ≠ t} → Fin d) (hf : Function.Injective f)
    (hn : ∀ s, f s ≠ i ∧ f s ≠ j ∧ (v t (f s))^2 ≠ (v s.val (f s))^2) :
    (v t i)^2 = (v t j)^2 := by
  classical
  choose a ha using fun m => tripleAvoid (v t m)
  let z := Function.extend f (fun s => v s.val (f s)) a
  have hz (s) : z (f s) = v s.val (f s) := hf.extend_apply _ _ _
  apply tripleSeparate hs hw z
  · intro m
    by_cases h : ∃ s, f s = m
    · obtain ⟨s,rfl⟩ := h
      rw [hz]
      exact (hn s).2.2
    · rw [show z m = a m from Function.extend_apply' _ _ _ h]
      exact ha _
  · intro s hst
    let l : {s : Fin k // s ≠ t} := ⟨s,hst⟩
    exact ⟨f l,(hn l).1,(hn l).2.1,by rw [hz]⟩

/-- A symmetric tensor presented by k products with distinct lines at each
site has a termwise power presentation already at order k+1. -/
theorem capDistinct_powers (hd : k < d) (hw : ∀ t, w t ≠ 0)
    (hv : ∀ m, Function.Injective (fun t => (v t m)^2)) (hs : Symmetric (weightedSum w v))
    (t : Fin k) (i j : Fin d) : (v t i)^2 = (v t j)^2 := by
  classical
  let B : Finset (Fin d) := {i,j}
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show
      Fintype.card {s : Fin k // s ≠ t} ≤ Fintype.card {m : Fin d // m ∉ B} by
    rw [Fintype.card_subtype_compl (fun s => s = t),Fintype.card_subtype_eq,
      Fintype.card_subtype_compl (fun m => m ∈ B), Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fin]
    have hb : B.card ≤ 2 := (card_insert_le i {j}).trans (by simp)
    omega)
  refine triplePowerLines hs (hw t) (fun s => (f s).val)
    (fun _ _ he => f.injective (Subtype.ext he)) (fun s => ?_)
  have hp := (f s).property
  simp [B] at hp
  exact ⟨hp.1,hp.2,(hv _).ne (Ne.symm s.property)⟩

theorem tripleShared_line (hs : Symmetric (weightedSum w v)) {t : Fin k} (hw : w t ≠ 0)
    {i j l : Fin d} (hi : l ≠ i) (hj : l ≠ j) (u : Circle)
    (ht : (v t l)^2 ≠ u^2) (hp : ∀ s, s ≠ t → (v s l)^2 = u^2) :
    (v t i)^2 = (v t j)^2 := by
  choose a ha using fun m => tripleAvoid (v t m)
  apply tripleSeparate hs hw (fun m => if m = l then u else a m)
  · intro m; split
    · subst m; exact ht
    · exact ha m
  · exact fun s hst => ⟨l,hi,hj,by simpa using hp s hst⟩

end FlatteningBorderRank.RealExample
