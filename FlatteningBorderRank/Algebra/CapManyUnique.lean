module

public import FlatteningBorderRank.Algebra.CapPairUnique

/-! # Identifiability from distinct real lines at each site -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Real

variable {d k : ℕ} {w w' : Fin k → ℝ} {v v' : Fin k → Fin d → Circle}

theorem manyTest_value (u : Fin d → Circle) (w : Fin k → ℝ)
    (v : Fin k → Fin d → Circle) :
    pairTest u (weightedSum w v) = ∑ t, w t * ∏ i, across (u i) (v t i) := by
  let q : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have h (x y : Circle) : along y (q * x) = across x y := by
    simp [show (q : ℂ) = Complex.I from rfl, Circle.coe_mul, along, dir, across,
      Complex.mul_re, Complex.mul_im]
    ring
  simp only [pairTest, capCorr, weightedSum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_assoc, ← mul_sum]
  exact congrArg (w t * ·) ((capCorr_atom (v t) (fun i => q * u i)).trans (by simp only [h]))

/-- A product test can single out any term while respecting tests already
prescribed on a set B of sites. Each other term needs one site outside B. -/
theorem manyTest_pick (hv : ∀ i, Function.Injective (fun j => (v j i)^2))
    (t : Fin k) (B : Finset (Fin d)) (hB : k-1 ≤ d-B.card)
    (z : Fin d → Circle) (hz : ∀ i ∈ B, (v t i)^2 ≠ (z i)^2) :
    ∃ u : Fin d → Circle, (∀ i ∈ B, u i = z i) ∧
      (∏ i, across (u i) (v t i)) ≠ 0 ∧
      ∀ s, s ≠ t → (∏ i, across (u i) (v s i)) = 0 := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show
      Fintype.card {s : Fin k // s ≠ t} ≤ Fintype.card {i : Fin d // i ∉ B} by
    rw [Fintype.card_subtype_compl (fun s => s = t), Fintype.card_subtype_eq,
      Fintype.card_subtype_compl (fun i => i ∈ B),Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fin]
    exact hB)
  let q : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hq : q^2 ≠ 1 := by
    intro h
    have hm := congrArg (fun x : Circle => (x : ℂ)) h
    rw [Circle.coe_pow,show (q : ℂ) = Complex.I from rfl,Complex.I_sq,Circle.coe_one] at hm
    norm_num at hm
  have aux (i : Fin d) : ∃ x : Circle, (i ∈ B → x = z i) ∧
      (v t i)^2 ≠ x^2 ∧ ∀ s, (f s).val = i → x = v s.val i := by
    by_cases h : ∃ s, (f s).val = i
    · obtain ⟨s,hs⟩ := h
      refine ⟨v s.val i,fun h => ((f s).property (hs.symm ▸ h)).elim,
        (hv i).ne (Ne.symm s.property), fun j hj => ?_⟩
      rw [f.injective (Subtype.ext (hs.trans hj.symm))]
    have he (s) (hs : (f s).val = i) : False := h ⟨s,hs⟩
    by_cases hi : i ∈ B
    · exact ⟨z i,fun _ => rfl,hz i hi,fun s hs => (he s hs).elim⟩
    refine ⟨q * v t i,fun h => (hi h).elim,?_,fun s hs => (he s hs).elim⟩
    rw [mul_pow]
    intro h
    exact hq (mul_right_cancel (h.symm.trans (one_mul _).symm))
  choose u hu ht hs using aux
  refine ⟨u,hu,prod_ne_zero_iff.mpr (fun i _ => mt (pairTest_zero _ _).mp (ht i)),?_⟩
  intro s he
  let a : {s : Fin k // s ≠ t} := ⟨s,he⟩
  apply prod_eq_zero (mem_univ (f a).val)
  rw [hs _ a rfl]
  exact across_self _

/-- Assign the competing terms to arbitrary distinct sites. Every original
label must match at one of those sites. -/
theorem manyTest_cover (hd : 2*k ≤ d+1) (hw : ∀ j, w j ≠ 0)
    (hv : ∀ i, Function.Injective (fun j => (v j i)^2))
    (he : weightedSum w v = weightedSum w' v')
    (f : Fin k → Fin d) (hf : Function.Injective f) (t : Fin k) :
    ∃ j, (v t (f j))^2 = (v' j (f j))^2 := by
  have : Nonempty (Fin k) := ⟨t⟩
  let B := univ.image f
  let z (i) := v' (Function.invFun f i) i
  have hz (j) : z (f j) = v' j (f j) := by
    simp only [z,Function.leftInverse_invFun hf j]
  by_contra! hm
  have hB : k-1 ≤ d-B.card := by
    rw [show B.card = k by simp [B,card_image_of_injective _ hf]]
    omega
  obtain ⟨u,hu,ht,hs⟩ := manyTest_pick hv t B hB z (by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [hz]
    exact hm j)
  have hhit (j) : (∏ i, across (u i) (v' j i)) = 0 := by
    apply prod_eq_zero (mem_univ (f j))
    rw [hu _ (mem_image_of_mem f (mem_univ _)),hz,across_self]
  have hx := congrArg (pairTest u) he
  simp only [manyTest_value,hhit,mul_zero,sum_const_zero] at hx
  rw [sum_eq_single_of_mem t (mem_univ t) (fun s _ h => by rw [hs s h,mul_zero])] at hx
  exact mul_ne_zero (hw t) ht hx

theorem manyTest_matching (hd : 2*k ≤ d+1) (hw : ∀ j, w j ≠ 0)
    (hv : ∀ i, Function.Injective (fun j => (v j i)^2))
    (he : weightedSum w v = weightedSum w' v')
    (f : Fin k → Fin d) (hf : Function.Injective f) :
    ∃ e : Equiv.Perm (Fin k), ∀ j, (v (e j) (f j))^2 = (v' j (f j))^2 := by
  choose a ha using manyTest_cover hd hw hv he f hf
  have hi : Function.Injective a := by
    intro t s h
    apply hv (f (a s))
    have ht := ha t
    rw [h] at ht
    exact ht.trans (ha s).symm
  let e := Equiv.ofBijective a (Finite.injective_iff_bijective.mp hi)
  refine ⟨e.symm,fun j => ?_⟩
  obtain ⟨t,rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  exact ha t

/-- Fix all but one competing label away from two specified sites. Changing
the site for the last label cannot change its match, by bijectivity. -/
theorem manyTest_lines (hd : 2*k ≤ d+1) (hw : ∀ j, w j ≠ 0)
    (hv : ∀ i, Function.Injective (fun j => (v j i)^2))
    (he : weightedSum w v = weightedSum w' v') :
    ∃ e : Equiv.Perm (Fin k), ∀ j i, (v (e j) i)^2 = (v' j i)^2 := by
  let a : Fin k → Fin d := fun j => ⟨j.val, by omega⟩
  have ha : Function.Injective a := fun _ _ h => Fin.ext (congrArg (fun j : Fin d => j.val) h)
  obtain ⟨e,he'⟩ := manyTest_matching hd hw hv he a ha
  refine ⟨e, fun j i => ?_⟩
  let B : Finset (Fin d) := {i, a j}
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show
      Fintype.card {s : Fin k // s ≠ j} ≤ Fintype.card {i : Fin d // i ∉ B} by
    rw [Fintype.card_subtype_compl (fun s => s = j),Fintype.card_subtype_eq,
      Fintype.card_subtype_compl (fun i => i ∈ B), Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fin]
    have hb : B.card ≤ 2 := (card_insert_le i {a j}).trans (by simp)
    omega)
  let g (l : Fin d) (t : Fin k) : Fin d := if h : t = j then l else (f ⟨t,h⟩).val
  have gi (l) (hl : l ∈ B) : Function.Injective (g l) := by
    intro s t h
    by_cases hs : s = j <;> by_cases ht : t = j
    · exact hs.trans ht.symm
    · simp only [g,dite_eq_left hs,dite_eq_right ht] at h
      exact ((f ⟨t,ht⟩).property (h ▸ hl)).elim
    · simp only [g,dite_eq_left ht,dite_eq_right hs] at h
      exact ((f ⟨s,hs⟩).property (h.symm ▸ hl)).elim
    · simp only [g,dite_eq_right ht,dite_eq_right hs] at h
      exact congrArg Subtype.val (f.injective (Subtype.ext h))
  obtain ⟨u,hu⟩ := manyTest_matching hd hw hv he (g i) (gi i (by simp [B]))
  obtain ⟨z,hz⟩ := manyTest_matching hd hw hv he (g (a j)) (gi _ (by simp [B]))
  have same (t) (ht : t ≠ j) : u t = z t := by
    apply hv (g i t)
    have hg : g i t = g (a j) t := by simp [g,ht]
    exact (hu t).trans (by rw [hg]; exact (hz t).symm)
  have hj : u j = z j := by
    obtain ⟨t,ht⟩ := z.surjective (u j)
    by_cases h : t = j
    · exact ht.symm.trans (congrArg z h)
    exact (h (u.injective ((same t h).trans ht))).elim
  have hzj : z j = e j := by
    apply hv (a j)
    have hz' := hz j
    simp only [g,dite_eq_left rfl] at hz'
    exact hz'.trans (he' j).symm
  simpa only [g,dite_eq_left rfl,hj,hzj] using hu j

theorem manyTest_weights (hd : k-1 ≤ d)
    (hv : ∀ i, Function.Injective (fun j => (v j i)^2))
    (he : weightedSum w v = weightedSum w' v) : w = w' := by
  funext t
  obtain ⟨u,_,ht,hs⟩ := manyTest_pick hv t ∅ (by simpa using hd) (v t) (by simp)
  have hx := congrArg (pairTest u) he
  have read (b : Fin k → ℝ) : pairTest u (weightedSum b v) = b t *
      ∏ i, across (u i) (v t i) := by
    rw [manyTest_value,sum_eq_single_of_mem t (mem_univ t)
      (fun s _ h => by rw [hs s h,mul_zero])]
  rw [read,read] at hx
  exact mul_right_cancel₀ ht hx

/-- A real binary special case of Kruskal's uniqueness theorem. The second
representation has no assumptions on its weights or factor lines. -/
theorem manyUnique (hk : 0 < k) (hd : 2*k ≤ d+1)
    (hw : ∀ t, w t ≠ 0) (hv : ∀ i, Function.Injective (fun t => (v t i)^2))
    (he : weightedSum w v = weightedSum w' v') : CapEquivalent w v w' v' := by
  obtain ⟨e,hl⟩ := manyTest_lines hd hw hv he
  have h (j i) : ∃ ε : ℝ, |ε| = 1 ∧ (v (e j) i : ℂ) = (ε : ℂ) * (v' j i : ℂ) := by
    have hs : (v (e j) i : ℂ)^2 = (v' j i : ℂ)^2 := by
      rw [← Circle.coe_pow,hl,Circle.coe_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h' | h'
    · exact ⟨1, by simp, by simp [h']⟩
    · exact ⟨-1, by simp, by simp [h']⟩
  choose ε hε hs using h
  let r j := w (e j) * ∏ i, ε j i
  have hr : CapEquivalent w v r v' := ⟨e,ε,hε,hs,fun _ => rfl⟩
  have hv' (i) : Function.Injective (fun j => (v' j i)^2) := by
    intro x y h
    exact e.injective ((hv i) ((hl x i).trans (h.trans (hl y i).symm)))
  have h₁ : k-1 ≤ d := Nat.sub_le_iff_le_add.mpr ((by omega : k ≤ 2*k).trans hd)
  rwa [← manyTest_weights h₁ hv' (hr.sum.symm.trans he)]

end FlatteningBorderRank.RealExample
end
end
