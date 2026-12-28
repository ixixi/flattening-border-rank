module

public import FlatteningBorderRank.Algebra.CapReflection
public import FlatteningBorderRank.Algebra.CapEvenSeries

/-! # The analytic minimizing branch at a large finite cap -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

open CapOpt
variable {k d : ℕ} {X : ℝ → CapVars k}

theorem capLift_continuous (k : ℕ) :
    Continuous (capLift : (CapRow k → ℝ) → Fin k → ℝ) := by
  apply continuous_pi
  intro i
  unfold capLift
  split_ifs <;> fun_prop

theorem CapLocal.value (h : CapLocal d k X) (hk : 2 ≤ k) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), F (t^2) = capCost d k t (X t) := by
  have hi := (nodeSet_strict (optNodes_mem hk)).injective
  have hl : AnalyticAt ℝ (fun t => capL d k t (X t)) 0 := by
    have ha := capL_analytic (x := (optNodes k,0)) d 0 hi (by simp)
    rw [← h.base] at ha
    exact ha.comp₂ analyticAt_id h.analytic
  have ha : AnalyticAt ℝ (fun t => capCost d k t (X t)) 0 :=
    ((capQ_analytic d _).comp h.analytic).fun_add ((analyticAt_id.fun_pow 2).fun_mul hl)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), capCost d k (-t) (X (-t)) = capCost d k t (X t) := by
    filter_upwards [h.parity hk,h.injective hk] with t hp ht
    rw [hp.1, ← hp.2.1, capCost, capCost, neg_sq, capL_flip hk _ _ ht, hp.2.1]
  obtain ⟨F,hF,_,hv⟩ := even_series ha he
  exact ⟨F,hF,hv⟩

/-- The local comparison is strict for either sign of t. For k = 2,
the single multiplier of the sum constraint is copied to both indices. -/
theorem capBranch (hk : 2 ≤ k) (hkd : k < d) : Nonempty (CapBranch d k) := by
  obtain ⟨μ,ha,hs,hr⟩ := capRegularity hk hkd
  obtain ⟨x,ν,hx,hx0,hν,hν0,he,hstrict⟩ := hr.minimum
  have H : CapLocal d k x := ⟨hx,hx0,he.mono fun _ h => h.1,hstrict⟩
  obtain ⟨Z,hZ,hZ0,hZ'⟩ := even_series hx ((H.parity hk).mono fun _ h => h.1)
  obtain ⟨F,hF,hF'⟩ := H.value hk
  refine ⟨⟨Z,fun t => capLift (ν t),F,hZ,hF,(capLift_continuous k).continuousAt.comp hν.continuousAt,
    hZ0.trans hx0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    exact capLift_zero _ _ hi
  · intro i hi
    simpa [hν0,hi] using ha i
  · intro i
    simpa [hν0] using hs i
  · filter_upwards [hZ',H.centered hk] with t hz hc
    rw [hz]; exact hc
  · filter_upwards [hZ',H.parity hk] with t hz hp
    rw [hz]; exact hp.2.2.2
  · filter_upwards [hZ',H.parity hk] with t hz hp
    rw [hz]; exact hp.2.1
  · filter_upwards [hZ',H.parity hk] with t hz hp
    rw [hz]; exact hp.2.2.1
  · filter_upwards [hZ',H.activity hk] with t hz hg i
    rw [hz]
    specialize hg i
    split at hg
    · exact hg.ge
    · exact hg.le
  · filter_upwards [hZ',H.activity hk] with t hz hg i
    rw [hz]
    specialize hg i
    split at hg
    · exact iff_of_true hg ‹_›
    · exact iff_of_false hg.ne' ‹_›
  · have hp : ∀ᶠ t in 𝓝 (0:ℝ), |(x t).2.2| < 1 := by
      filter_upwards [H.parity hk] with t h
      rw [h.2.2.2]; norm_num
    filter_upwards [hZ',he,H.injective hk,hp] with t hz hh hi h₁ u
    rw [hz]
    have hl : AnalyticAt ℝ (capL d k t) (x t) := (capL_analytic d t hi h₁).curry_right
    have hg : ∀ i, AnalyticAt ℝ (fun z => capG d k t z i) (x t) :=
      fun i => (capG_analytic d t hi h₁ i).curry_right
    have hd := hh.2 u
    rw [cap_lag_eq, lag_gradient (L := capL d k) (G := capG d k) (t := t) hl hg] at hd
    exact hd
  · filter_upwards [hZ',hF'] with t hz hf
    rw [hz]
    exact hf
  · filter_upwards [hstrict,(continuousAt_fst (p := ((0:ℝ),((optNodes k,0) : CapVars k)))).eventually
      hZ'] with z h hz ht hg hn
    rw [hz] at hn ⊢
    exact h ht (capRows_nonneg hg) hn

end FlatteningBorderRank.RealExample
end
end
