module

public import FlatteningBorderRank.Algebra.TripleLines

/-! # When a symmetric three-term tensor need not be presented by powers -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d k : ℕ} {w : Fin k → ℝ} {v : Fin k → Fin d → Circle}

theorem capPower_signs (hd : 0 < d) (w : Fin k → ℝ) (v : Fin k → Fin d → Circle)
    (hv : ∀ t i j, (v t i)^2 = (v t j)^2) :
    ∃ (u : Fin k → Circle) (r : Fin k → ℝ), CapEquivalent w v r (fun t _ => u t) := by
  let u := fun t => v t ⟨0,hd⟩
  have h (t i) : ∃ a : ℝ, |a| = 1 ∧ (v t i : ℂ) = (a : ℂ) * (u t : ℂ) := by
    have hsq : (v t i : ℂ)^2 = (u t : ℂ)^2 := by rw [← Circle.coe_pow,hv t i ⟨0,hd⟩,Circle.coe_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
    · exact ⟨1, by simp, by simp [h']⟩
    · exact ⟨-1, by simp, by simp [h']⟩
  choose ε hε he using h
  exact ⟨u,_,Equiv.refl _,ε,hε,he,fun j => rfl⟩

theorem tripleShared_power (hs : Symmetric (weightedSum w v)) (i : Fin d) (z : Circle)
    (hc : ∀ t, w t ≠ 0 → (v t i)^2 = z^2) :
    ∃ a : ℝ, weightedSum w v = a • capAtom (fun _ => z) := by
  let q : Fin d → Circle := fun _ => z
  let Y := capRotate q⁻¹ (weightedSum w v)
  have hi (a : FullIdx (format d)) (ha : a i = 1) : Y a = 0 := by
    unfold Y
    rw [capRotate_weighted,weightedSum]
    apply sum_eq_zero
    intro t _
    by_cases ht : w t = 0
    · rw [ht, zero_mul]
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ i)
    rw [ha]
    have hh := (pairTest_zero _ _).mpr (hc t ht)
    change (↑(z⁻¹ * v t i) : ℂ).im = 0
    simp [Circle.coe_mul,Complex.mul_im]
    unfold across dir at hh
    norm_num at hh
    linarith
  have hz (a : FullIdx (format d)) (ha : a ≠ 0) : Y a = 0 := by
    obtain ⟨m,hm⟩ := Function.ne_iff.mp ha
    let p := Equiv.swap i m
    have hp : reorder p Y = Y := by
      unfold Y; rw [capRotate_reorder,hs]; rfl
    rw [← hp]
    apply hi
    change a (p.symm i) = 1
    rw [show p.symm i = m by simp [p]]
    change a m ≠ 0 at hm
    exact (show ∀ x : Fin 2, x ≠ 0 → x = 1 by decide) _ hm
  have he : Y = weightedSum (fun _ : Fin 1 => Y 0) (fun _ (_ : Fin d) => (1:Circle)) := by
    funext a
    by_cases ha : a = 0
    · simp [ha,weightedSum,dir]
    · rw [hz a ha]
      obtain ⟨m,hm⟩ := Function.ne_iff.mp ha
      change a m ≠ 0 at hm
      simp only [weightedSum,Fin.sum_univ_one]
      rw [prod_eq_zero (mem_univ m) (by simp [dir,hm]),mul_zero]
  have hr := congrArg (capRotate q) he
  unfold Y at hr
  rw [← capRotate_mul,mul_inv_cancel,capRotate_one,capRotate_weighted] at hr
  refine ⟨Y 0,hr.trans ?_⟩
  funext a
  simp [weightedSum,capAtom,Y,q]

theorem tripleOutside (hd : 6 ≤ d) (B : Finset (Fin d)) (hb : B.card ≤ 3) (i j : Fin d) :
    ∃ l, l ∉ B ∧ l ≠ i ∧ l ≠ j := by
  have he : (insert i (insert j B)).card < (univ : Finset (Fin d)).card := by
    rw [card_univ,Fintype.card_fin]
    have := card_insert_le i (insert j B)
    have := card_insert_le j B
    omega
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card he
  simp only [mem_insert,not_or] at hl
  exact ⟨l,hl.2.2,hl.1,hl.2.1⟩

/-- Either all terms are powers up to signs, or at most two powers suffice,
one of them retaining its original coefficient bound. -/
theorem tripleDecompose {w : Fin 3 → ℝ} {v : Fin 3 → Fin d → Circle}
    (hd : 6 ≤ d) (hw : ∀ t, w t ≠ 0) (hb : ∀ t, |w t| ≤ 1)
    (hs : Symmetric (weightedSum w v)) :
    (∀ t i j, (v t i)^2 = (v t j)^2) ∨
    ∃ (a b : ℝ) (u z : Circle), |b| ≤ 1 ∧
      weightedSum w v = a • capAtom (fun _ => u) + b • capAtom (fun _ => z) := by
  by_cases hc : ∃ (i : Fin d) (z : Circle), ∀ t, (v t i)^2 = z^2
  · obtain ⟨i,z,he⟩ := hc
    obtain ⟨a,ha⟩ := tripleShared_power hs i z fun t _ => he t
    exact Or.inr ⟨a,0,z,z,by simp,by simpa⟩
  by_cases ht : ∀ (a b : Fin 3), a ≠ b → ∀ B : Finset (Fin d), B.card ≤ 3 →
      ∃ i, i ∉ B ∧ (v a i)^2 ≠ (v b i)^2
  · left
    intro t i j
    let B : Finset (Fin d) := {i,j}
    have hB : B.card ≤ 2 := (card_insert_le i {j}).trans (by simp)
    obtain ⟨b,c,he,hn,hcov⟩ : ∃ b c, t ≠ b ∧ t ≠ c ∧ ∀ s : Fin 3, s ≠ t → s = b ∨ s = c := by
      fin_cases t <;> decide
    obtain ⟨l,hl,h₁⟩ := ht t b he B (by omega)
    obtain ⟨m,hm,h₂⟩ := ht t c hn (insert l B) (by have := card_insert_le l B; omega)
    simp [B] at hl hm
    choose f hf using fun n => tripleAvoid (v t n)
    apply tripleSeparate hs (hw t) (fun n => if n = l then v b l else if n = m then v c m else f n)
    · intro n
      split
      · subst n; exact h₁
      split
      · subst n; exact h₂
      exact hf _
    · intro s hst
      rcases hcov s hst with rfl|rfl
      · exact ⟨l,hl.1,hl.2,by simp⟩
      · exact ⟨m,hm.2.1,hm.2.2,by simp [hm.1]⟩
  right
  push Not at ht
  obtain ⟨b,c,hbc,B,hB,hmatch⟩ := ht
  obtain ⟨t,hcov⟩ : ∃ t : Fin 3, ∀ s, s ≠ t → s = b ∨ s = c := by
    fin_cases b <;> fin_cases c <;> first | exact (hbc rfl).elim | decide
  have h (l) (hl : l ∉ B) (s) (hst : s ≠ t) : (v s l)^2 = (v b l)^2 := by
    rcases hcov s hst with rfl|rfl
    · rfl
    · exact (hmatch l hl).symm
  have ht (i j) : (v t i)^2 = (v t j)^2 := by
    obtain ⟨l,hl,hi,hj⟩ := tripleOutside hd B hB i j
    apply tripleShared_line hs (hw t) hi hj (v b l) _ (h l hl)
    intro he
    exact hc ⟨l,v b l,fun s => if e : s = t then e.symm ▸ he else h l hl s e⟩
  obtain ⟨r,hr⟩ : ∃ r : ℝ, |r| ≤ 1 ∧
      ∃ z, w t • capAtom (v t) = r • capAtom (fun _ => z) := by
    obtain ⟨z,r,he⟩ := capPower_signs (by omega : 0 < d) (fun _ : Fin 1 => w t)
      (fun _ => v t) (fun _ => ht)
    have h₁ := he.symm.bound (c := 1) (A := 1) (fun _ => by simpa using hb t) 0
    refine ⟨r 0,by simpa using h₁,z 0,?_⟩
    funext a
    simpa [weightedSum,Fin.sum_univ_one,capAtom] using congrFun he.sum a
  obtain ⟨hr,z,hz⟩ := hr
  have hz' : Symmetric (r • capAtom (fun _ : Fin d => z)) := by
    simpa [show (r • capAtom (fun _ : Fin d => z)) =
      weightedSum (fun _ : Fin 1 => r) (fun _ _ => z) by
        funext a; simp [weightedSum,capAtom]] using
      (symmWeighted (d := d) (fun _ : Fin 1 => r) (fun _ => z))
  let W := fun s => if s = t then (0 : ℝ) else w s
  have he : weightedSum w v - r • capAtom (fun _ => z) = weightedSum W v := by
    rw [← hz]
    funext a
    rw [Pi.sub_apply,sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, weightedSum, weightedSum, ← sum_sub_distrib]
    rw [sum_eq_single_of_mem t (mem_univ _) (by intro s _ hh; simp [W,hh])]
    simp [W,capAtom]
  have hy := hs.sub hz'
  rw [he] at hy
  obtain ⟨l,hl,_,_⟩ := tripleOutside hd B hB ⟨0,by omega⟩ ⟨0,by omega⟩
  obtain ⟨a,ha⟩ := tripleShared_power hy l (v b l) fun s hne =>
    h l hl s (by intro e; simp [W,e] at hne)
  exact ⟨a,r,v b l,z,hr,sub_eq_iff_eq_add.mp (he.trans ha)⟩

end FlatteningBorderRank.RealExample
