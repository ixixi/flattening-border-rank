module

public import FlatteningBorderRank.Algebra.CapQuadratic
public import FlatteningBorderRank.Algebra.CapImplicit
public import FlatteningBorderRank.Algebra.CapRegular

/-! # The reduced active constraints and their dual variables -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

open CapOpt
variable {k d : ℕ}

/-- Only one constraint is retained for two nodes. -/
abbrev CapRow (k : ℕ) := {i : Fin k // capActive i ∧ (k = 2 → i.val = 0)}

def capFirst (hk : k = 2) : CapRow k :=
  ⟨⟨0,by omega⟩, Or.inl hk, fun _ => rfl⟩

def capReduce (g : Fin k → ℝ) (j : CapRow k) : ℝ :=
  if k = 2 then ∑ i, g i else g j.val

def capLift (μ : CapRow k → ℝ) (i : Fin k) : ℝ :=
  if hk : k = 2 then μ (capFirst hk)
  else if hi : capActive i then μ ⟨i,hi,fun h => (hk h).elim⟩ else 0

def capRows (d k : ℕ) (t : ℝ) (x : CapVars k) := capReduce (capG d k t x)

theorem capLift_row (μ : CapRow k → ℝ) (j : CapRow k) : capLift μ j.val = μ j := by
  unfold capLift
  split
  · next hk =>
    congr 1
    exact Subtype.ext (Fin.ext (j.property.2 hk).symm)
  · exact dite_eq_left j.property.1

theorem capLift_zero (μ : CapRow k → ℝ) (i : Fin k) (hi : ¬capActive i) :
    capLift μ i = 0 := by
  have hk : k ≠ 2 := fun h => hi (.inl h)
  simp [capLift, hk, hi]

theorem capLift_two (μ : CapRow k → ℝ) (hk : k = 2) (i j : Fin k) :
    capLift μ i = capLift μ j := by
  simp [capLift,hk]

theorem capLift_restrict {η : Fin k → ℝ} (h : ∀ i, ¬capActive i → η i = 0)
    (h₂ : k = 2 → ∀ i j, η i = η j) : capLift (fun j => η j.val) = η := by
  funext i
  by_cases hk : k = 2
  · exact (dite_eq_left hk).trans (h₂ hk _ _)
  by_cases hi : capActive i
  · simp [capLift,hk,hi]
  · rw [capLift_zero _ _ hi, h _ hi]

theorem capLift_pair (μ : CapRow k → ℝ) (g : Fin k → ℝ) :
    (∑ j, μ j * capReduce g j) = ∑ i, capLift μ i * g i := by
  by_cases hk : k = 2
  · rw [sum_eq_single (capFirst hk)]
    · simp [capReduce, capLift, hk, mul_sum]
    · intro b _ h
      exact (h (Subtype.ext (Fin.ext (b.property.2 hk)))).elim
    · simp
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro i hi
    have hn : ¬capActive i := fun h => hi ⟨⟨i,h,fun he => (hk he).elim⟩,rfl⟩
    rw [capLift_zero _ _ hn, zero_mul]
  · intro j
    rw [capLift_row]
    simp [capReduce,hk]

theorem capReduce_zero (g : Fin k → ℝ) :
    capReduce g = 0 ↔
    (k = 2 → (∑ i, g i) = 0) ∧ (k ≠ 2 → ∀ i, capActive i → g i = 0) := by
  refine ⟨fun h => ⟨fun hk => ?_, fun hk i hi => ?_⟩, fun h => ?_⟩
  · simpa [capReduce,hk] using congrFun h (capFirst hk)
  · simpa [capReduce,hk] using congrFun h ⟨i,hi,fun he => (hk he).elim⟩
  · funext j
    unfold capReduce
    split
    · exact h.1 ‹_›
    · exact h.2 ‹_› _ j.property.1

theorem capRows_nonneg {t : ℝ} {x : CapVars k} (h : ∀ i, 0 ≤ capG d k t x i)
    (j : CapRow k) : 0 ≤ capRows d k t x j := by
  unfold capRows capReduce
  split
  · exact sum_nonneg fun i _ => h i
  · exact h j.val

theorem capRows_analytic (hk : 2 ≤ k) (d : ℕ) (j : CapRow k) :
    AnalyticAt ℝ (fun z : ℝ × CapVars k => capRows d k z.1 z.2 j) (0,optNodes k,0) := by
  have h (i : Fin k) := capG_analytic (x := (optNodes k,0)) d 0
    (nodeSet_strict (optNodes_mem hk)).injective (by simp) i
  unfold capRows capReduce
  by_cases he : k = 2
  · simp only [he, ite_true]
    exact Finset.analyticAt_fun_sum _ fun i _ => h i
  · simp only [he, ite_false]
    exact h j.val

theorem cap_lag_eq (d : ℕ) (t : ℝ) (μ : CapRow k → ℝ) :
    lag (capL d k) (capRows d k) (t,μ) = lag (capL d k) (capG d k) (t,capLift μ) := by
  funext x
  unfold lag capRows
  rw [capLift_pair]

theorem capLift_gradient (hk : 2 ≤ k) (d : ℕ) (μ : CapRow k → ℝ) (h : CapVars k) :
    (∑ j, μ j * fderiv ℝ (fun x => capRows d k 0 x j) (optNodes k,0) h) =
      ∑ i, capLift μ i * fderiv ℝ (fun x => capG d k 0 x i) (optNodes k,0) h := by
  have hL : AnalyticAt ℝ (capL d k 0) (optNodes k,0) :=
    (capL_analytic (x := (optNodes k,0)) d 0 (nodeSet_strict (optNodes_mem hk)).injective
      (by simp)).curry_right
  have hR : ∀ j, AnalyticAt ℝ (fun x => capRows d k 0 x j) (optNodes k,0) :=
    fun j => (capRows_analytic hk d j).curry_right
  have hG : ∀ j, AnalyticAt ℝ (fun x => capG d k 0 x j) (optNodes k,0) :=
    fun j => (capG_analytic (x := (optNodes k,0)) d 0 (nodeSet_strict
      (optNodes_mem hk)).injective (by simp) j).curry_right
  have he := lag_gradient (L := capL d k) (G := capRows d k) (t := 0) hL hR μ h
  rw [cap_lag_eq, lag_gradient (L := capL d k) (G := capG d k) (t := 0) hL hG] at he
  exact sub_right_inj.mp he.symm

end FlatteningBorderRank.RealExample
end
end
