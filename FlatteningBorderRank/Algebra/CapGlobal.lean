module

public import FlatteningBorderRank.Algebra.CapBranch
public import FlatteningBorderRank.Algebra.CapBridge
public import FlatteningBorderRank.Algebra.CapExpansion
public import FlatteningBorderRank.Algebra.CapSymmetry

/-! # All global optima at sufficiently large finite caps -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

variable {d k : ℕ} {c : ℂ}

namespace CapBranch
variable (B : CapBranch d k)

/-- The local analytic solution describes every minimizing decomposition
on one terminal interval, including all its normalized signed weights. -/
theorem global_minimum (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∀ᶠ A in atTop, ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      gap d k c A = B.F ((gapScale k A)^2) ∧
      ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle), gapPhase c u (k-1) = 1 ∧
        CapAligned c A (gapScale k A) w v e u
          (capWeight k (gapScale k A) (B.X ((gapScale k A)^2))) (B.X ((gapScale k A)^2)).1 := by
  let P (A : ℝ) (w : Fin k → ℝ) (v : Fin k → Fin d → Circle) :=
    gap d k c A = B.F ((gapScale k A)^2) ∧
    ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle), gapPhase c u (k-1) = 1 ∧
      CapAligned c A (gapScale k A) w v e u
        (capWeight k (gapScale k A) (B.X ((gapScale k A)^2))) (B.X ((gapScale k A)^2)).1
  by_contra h
  let S := {A : ℝ | ¬ ∀ w v, (∀ j, |w j| ≤ A * ‖c‖) →
    gapError c k (weightedSum w v) = gap d k c A → P A w v}
  let l := atTop ⊓ 𝓟 S
  have hn : l.NeBot := frequently_iff_neBot.mp (not_eventually.mp h)
  have ha : Tendsto id l atTop := tendsto_id.mono_left inf_le_left
  have hs : ∀ᶠ A in l, A ∈ S :=
    (eventually_principal.mpr fun _ h' => h').filter_mono inf_le_right
  have hp (A) (hA : A ∈ S) : ∃ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) ∧ gapError c k (weightedSum w v) = gap d k c A ∧ ¬ P A w v := by
    simp only [S, Set.mem_ofPred_eq, not_forall, exists_prop] at hA
    exact hA
  choose! w v hw he hno using hp
  obtain ⟨f,e,u,b,y,hf,_,hy,_,hp',hr,hc'⟩ := capProfile (w := w) (v := v)
    hk hkd hc ha (hs.mono hw) (hs.mono he)
  have hx := B.compare hk hkd hc (ha.mono_left hf) ((hs.mono he).filter_mono hf) hy hp' hr hc'
  obtain ⟨A,hA,h₁,h₂,h₃⟩ := ((hs.filter_mono hf).and hx).exists
  exact hno A hA ⟨h₂,e,u A,h₁,h₃⟩

theorem aligned (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∀ᶠ A in atTop, ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle), gapPhase c u (k-1) = 1 ∧
        CapAligned c A (gapScale k A) w v e u
          (capWeight k (gapScale k A) (B.X ((gapScale k A)^2))) (B.X ((gapScale k A)^2)).1 :=
  (B.global_minimum hk hkd hc).mono fun _ h w v hw he => (h w v hw he).2

include B in
theorem common (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∀ᶠ A in atTop, ∃ b x : Fin k → ℝ, ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle), gapPhase c u (k-1) = 1 ∧
        CapAligned c A (gapScale k A) w v e u b x :=
  (B.aligned hk hkd hc).mono fun _ h => ⟨_,_,h⟩

theorem minimum_value (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∀ᶠ A in atTop, gap d k c A = B.F ((gapScale k A)^2) ∧
      symGap d k c A = B.F ((gapScale k A)^2) := by
  filter_upwards [eventually_gt_atTop 0, B.global_minimum hk hkd hc, gap_eq_symGap hk hkd hc]
    with A hA h heq
  obtain ⟨w,v,hw,he⟩ := gap_attained d k c hA.le
  exact ⟨(h w v hw he).1,heq.symm.trans (h w v hw he).1⟩

theorem ordered (hk : 2 ≤ k) : ∀ᶠ s in 𝓝 (0:ℝ), StrictAnti (B.X s).1 := by
  have h (i j : Fin k) : ∀ᶠ s in 𝓝 (0:ℝ), i < j → (B.X s).1 j < (B.X s).1 i := by
    by_cases hij : i < j
    · have hx := B.analytic.continuousAt.tendsto.fst_nhds
      rw [B.base] at hx
      exact ((tendsto_pi_nhds.mp hx j).eventually_lt (tendsto_pi_nhds.mp hx i)
        (nodeSet_strict (optNodes_mem hk) hij)).mono fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => (hij h').elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with s hs
  exact fun i j hij => hs i j hij

/-- The common decreasing list labels the active terms in every optimum. -/
theorem saturation (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∀ᶠ A in atTop, StrictAnti (B.X ((gapScale k A)^2)).1 ∧
    ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle), gapPhase c u (k-1) = 1 ∧
        CapAligned c A (gapScale k A) w v e u
          (capWeight k (gapScale k A) (B.X ((gapScale k A)^2))) (B.X ((gapScale k A)^2)).1 ∧
        ∀ j, |w (e j)| = A * ‖c‖ ↔ capActive j := by
  have ht := gapScale_tendsto hk
  have hs : Tendsto (fun A => (gapScale k A)^2) atTop (𝓝 0) := by simpa using ht.pow 2
  filter_upwards [eventually_gt_atTop 0, B.aligned hk hkd hc, hs.eventually (B.ordered hk),
    ht.eventually B.active, ht.eventually B.centered] with A hA h ho ha hz
  refine ⟨ho,fun w v hw he => ?_⟩
  obtain ⟨e,u,hp,hal⟩ := h w v hw he
  refine ⟨e,u,hp,hal,fun j => ?_⟩
  rw [capHit_iff hc hA hal, ← ha j, capG, capCenter_eq hz]
  constructor <;> intro h' <;> linarith

end CapBranch

end FlatteningBorderRank.RealExample
end
end
