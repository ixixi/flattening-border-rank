module

public import FlatteningBorderRank.Algebra.CapPairStable

/-! # Uniqueness of a sum of two products with independent local factors -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Real

variable {d : ℕ} {a θ : ℝ}
  {w w' : Fin 2 → ℝ} {v v' : Fin 2 → Fin d → Circle}

/-- Test a tensor against perpendiculars to a prescribed family of lines. -/
def pairTest (u : Fin d → Circle) (Y : Arr ℝ (format d)) : ℝ :=
  let q : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  capCorr Y (fun i => q * u i)

theorem pairTest_value (u : Fin d → Circle) (w : Fin 2 → ℝ)
    (v : Fin 2 → Fin d → Circle) :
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

theorem pairTest_zero (u z : Circle) : across u z = 0 ↔ z^2 = u^2 := by
  have h : across u z = ((z * u⁻¹ : Circle) : ℂ).im := by
    simp [across,dir,Circle.coe_mul,Complex.mul_im]
    ring
  rw [h, ← Complex.conj_eq_iff_im, ← Circle.coe_inv_eq_conj]
  have he (x : Circle) : ((x⁻¹ : Circle) : ℂ) = (x : ℂ) ↔ x*x = 1 :=
    ⟨fun he => inv_eq_iff_mul_eq_one.mp (Circle.ext he),
      fun he => congrArg (fun y : Circle => (y : ℂ)) (inv_eq_iff_mul_eq_one.mpr he)⟩
  rw [he, ← sq, mul_pow, inv_pow, ← div_eq_mul_inv, div_eq_one]

/-- Kill the two competing terms in slots i and j. A third slot kills term s,
so one of the first two slots must have killed the remaining term t. -/
theorem pairTest_detect (hw : ∀ t, w t ≠ 0)
    (he : weightedSum w v = weightedSum w' v')
    (i j l : Fin d) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (t s : Fin 2) (ht : ∀ n, (v t n)^2 ≠ (v s n)^2) (hs : t ≠ s) :
    (v t i)^2 = (v' 0 i)^2 ∨ (v t j)^2 = (v' 1 j)^2 := by
  let u n := if n = i then v' 0 n else if n = j then v' 1 n else v s n
  have h0 : ∏ n, across (u n) (v' 0 n) = 0 :=
    prod_eq_zero (mem_univ i) (by simp [u,across_self])
  have h1 : ∏ n, across (u n) (v' 1 n) = 0 :=
    prod_eq_zero (mem_univ j) (by simp [u,Ne.symm hij,across_self])
  have h2 : ∏ n, across (u n) (v s n) = 0 :=
    prod_eq_zero (mem_univ l) (by simp [u,hli,hlj,across_self])
  have hx := congrArg (pairTest u) he
  rw [pairTest_value,pairTest_value,Fin.sum_univ_two,Fin.sum_univ_two,h0,h1,
    mul_zero,mul_zero,add_zero] at hx
  have hz : w t * (∏ n, across (u n) (v t n)) = 0 := by
    fin_cases t <;> fin_cases s
    · exact (hs rfl).elim
    · change (∏ n, across (u n) (v 1 n)) = 0 at h2
      rw [h2,mul_zero,add_zero] at hx
      exact hx
    · change (∏ n, across (u n) (v 0 n)) = 0 at h2
      rw [h2,mul_zero,zero_add] at hx
      exact hx
    · exact (hs rfl).elim
  obtain ⟨n,_,hn⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (hw t))
  rw [pairTest_zero] at hn
  by_cases hi : n = i
  · left; simpa [hi,u] using hn
  by_cases hj : n = j
  · right; simpa [hj,u,Ne.symm hij] using hn
  exact (ht n (by simpa only [u,ite_eq_right hi,ite_eq_right hj] using hn)).elim

theorem pairTest_lines (hd : 3 ≤ d) (hw : ∀ t, w t ≠ 0)
    (hv : ∀ i, (v 0 i)^2 ≠ (v 1 i)^2) (he : weightedSum w v = weightedSum w' v') :
    ∃ e : Equiv.Perm (Fin 2), ∀ j i, (v (e j) i)^2 = (v' j i)^2 := by
  have third (i j : Fin d) : ∃ l : Fin d, l ≠ i ∧ l ≠ j := by
    have hc : #{i,j} < #(univ : Finset (Fin d)) := by
      have ht := card_insert_le i ({j} : Finset (Fin d))
      simp only [card_singleton] at ht
      rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card hc
    exact ⟨l,by simpa using hl⟩
  have cross (i j : Fin d) (hij : i ≠ j) :
      ((v 0 i)^2 = (v' 0 i)^2 ∧ (v 1 j)^2 = (v' 1 j)^2) ∨
      ((v 1 i)^2 = (v' 0 i)^2 ∧ (v 0 j)^2 = (v' 1 j)^2) := by
    obtain ⟨l,hi,hj⟩ := third i j
    have h := pairTest_detect hw he i j l hij hi hj
    rcases h 0 1 hv (by decide) with h0|h0 <;>
      rcases h 1 0 (fun n => Ne.symm (hv n)) (by decide) with h1|h1
    · exact (hv i (h0.trans h1.symm)).elim
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inr ⟨h1,h0⟩
    · exact (hv j (h0.trans h1.symm)).elim
  let a : Fin d := ⟨0, by omega⟩
  by_cases ha : (v 0 a)^2 = (v' 0 a)^2
  · have h0 (i) : (v 0 i)^2 = (v' 0 i)^2 := by
      obtain ⟨l,hi,hj⟩ := third i a
      have hl := ((cross a l hj.symm).resolve_right
        (fun h => hv a (ha.trans h.1.symm))).2
      exact ((cross i l hi.symm).resolve_right (fun h => hv l (h.2.trans hl.symm))).1
    refine ⟨Equiv.refl _,?_⟩
    intro j i
    fin_cases j
    · exact h0 i
    · obtain ⟨l,hi,_⟩ := third i i
      exact ((cross l i hi).resolve_right (fun h => hv l ((h0 l).trans h.1.symm))).2
  · have h1 (i) : (v 1 i)^2 = (v' 0 i)^2 := by
      obtain ⟨l,hi,hj⟩ := third i a
      have hl := ((cross a l hj.symm).resolve_left (fun h => ha h.1)).2
      exact ((cross i l hi.symm).resolve_left (fun h => hv l (hl.trans h.2.symm))).1
    refine ⟨Equiv.swap 0 1,?_⟩
    intro j i
    fin_cases j
    · simpa using h1 i
    · obtain ⟨l,hi,_⟩ := third i i
      simpa using ((cross l i hi).resolve_left (fun h => hv l (h.1.trans (h1 l).symm))).2

/-- Once the two families of lines are fixed, one product test per term reads its weight. -/
theorem pairTest_weights (hd : 0 < d) (hv : ∀ i, (v 0 i)^2 ≠ (v 1 i)^2)
    (he : weightedSum w v = weightedSum w' v) : w = w' := by
  have hn (t : Fin 2) : ∏ i, across (v t i) (v t i) = 0 :=
    prod_eq_zero (mem_univ (⟨0,hd⟩ : Fin d)) (across_self _)
  funext t
  fin_cases t
  · have hx := congrArg (pairTest (v 1)) he
    simp only [pairTest_value,Fin.sum_univ_two,hn,mul_zero,add_zero] at hx
    exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i _ => mt (pairTest_zero _ _).mp (hv i)) hx
  · have hx := congrArg (pairTest (v 0)) he
    simp only [pairTest_value,Fin.sum_univ_two,hn,mul_zero,zero_add] at hx
    exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i _ => mt (pairTest_zero _ _).mp (hv i).symm) hx

/-- Two nonzero products with independent factors at each site have a unique
two-term representation up to signs and order, with no restriction on the other weights. -/
theorem pairUnique (hd : 3 ≤ d) (hw : ∀ t, w t ≠ 0)
    (hv : ∀ i, (v 0 i)^2 ≠ (v 1 i)^2) (he : weightedSum w v = weightedSum w' v') :
    CapEquivalent w v w' v' := by
  obtain ⟨e,hl⟩ := pairTest_lines hd hw hv he
  have h (j i) : ∃ ε : ℝ, |ε| = 1 ∧ (v (e j) i : ℂ) = (ε : ℂ) * (v' j i : ℂ) := by
    have hs : (v (e j) i : ℂ)^2 = (v' j i : ℂ)^2 := by
      rw [← Circle.coe_pow,hl,Circle.coe_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h' | h'
    · exact ⟨1, by simp, by simp [h']⟩
    · exact ⟨-1, by simp, by simp [h']⟩
  choose ε hε hs using h
  let r j := w (e j) * ∏ i, ε j i
  have hr : CapEquivalent w v r v' := ⟨e,ε,hε,hs,fun _ => rfl⟩
  have hv' (i) : (v' 0 i)^2 ≠ (v' 1 i)^2 := by
    rw [← hl,← hl]
    have hne := e.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    generalize e 0 = s, e 1 = t at *
    fin_cases s <;> fin_cases t <;> first | exact (hne rfl).elim | exact hv i | exact (hv i).symm
  rwa [← pairTest_weights (by omega) hv' (hr.sum.symm.trans he)]

theorem pairRotate_unique (hd : 3 ≤ d) (ha : 0 < a) (u : Circle) (hθ : 0 < θ)
    (hp : d*θ < π) (q : Fin d → Circle)
    (he : weightedSum ![a,-a] (fun j i => q i * (![u, Circle.exp θ*u] : Fin 2 → Circle) j) =
      weightedSum w' v') :
    CapEquivalent ![a,-a] (fun j i => q i * (![u, Circle.exp θ*u] : Fin 2 → Circle) j) w' v' := by
  apply pairUnique hd _ _ he
  · intro t
    fin_cases t <;> simp [ha.ne']
  · intro i
    have ht : 2*θ < π := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ d by omega)) hθ.le) hp
    intro h
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,mul_left_cancel_iff] at h
    have hn : (Circle.exp θ)^2 = 1 := mul_right_cancel (h.symm.trans (one_mul _).symm)
    have hi := congrArg (fun z : Circle => (z : ℂ).im) hn
    rw [← Circle.exp_natCast_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Circle.coe_one,Complex.one_im] at hi
    norm_num at hi
    exact (sin_pos_of_pos_of_lt_pi (by positivity) ht).ne hi.symm

end FlatteningBorderRank.RealExample
end
end
