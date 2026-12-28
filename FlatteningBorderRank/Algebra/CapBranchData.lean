module

public import FlatteningBorderRank.Algebra.CapMultipliers
public import FlatteningBorderRank.Algebra.CapDefs
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # The branch in regular coordinates -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

/-- The local certificate combines stationarity, the active set and the
strict comparison with every other nearby feasible tuple. -/
structure CapBranch (d k : ℕ) where
  X : ℝ → CapVars k
  η : ℝ → (Fin k → ℝ)
  F : ℝ → ℝ
  analytic : AnalyticAt ℝ X 0
  analyticValue : AnalyticAt ℝ F 0
  continuous : ContinuousAt η 0
  base : X 0 = (optNodes k,0)
  inactive : ∀ i, ¬capActive i → η 0 i = 0
  positive : ∀ i, capActive i → 0 < η 0 i
  slope : ∀ i, nodeSlope (optNodes k) (η 0) i =
    2 * ↑(d.choose (k+1)) * optNodes k i
  centered : ∀ᶠ t in 𝓝 (0:ℝ), ∑ i, (X (t^2)).1 i = 0
  phase : ∀ᶠ t in 𝓝 (0:ℝ), (X (t^2)).2.2 = 0
  flip : ∀ᶠ t in 𝓝 (0:ℝ), capFlip k (X (t^2)) = X (t^2)
  rev : ∀ᶠ t in 𝓝 (0:ℝ), capRev k (X (t^2)) = X (t^2)
  feasible : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 ≤ capG d k t (X (t^2)) i
  active : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, capG d k t (X (t^2)) i = 0 ↔ capActive i
  stationary : ∀ᶠ t in 𝓝 (0:ℝ), ∀ h : CapVars k,
    fderiv ℝ (capQ d k) (X (t^2)) h + t^2 * (fderiv ℝ (capL d k t) (X (t^2)) h -
      ∑ i, η t i * fderiv ℝ (fun x => capG d k t x i) (X (t^2)) h) = 0
  value : ∀ᶠ t in 𝓝 (0:ℝ), F (t^2) = capQ d k (X (t^2)) + t^2 * capL d k t (X (t^2))
  strict : ∀ᶠ z : ℝ × CapVars k in 𝓝 (0,optNodes k,0), z.1 ≠ 0 →
    (∀ i, 0 ≤ capG d k z.1 z.2 i) → z.2 ≠ X (z.1^2) →
    capQ d k (X (z.1^2)) + z.1^2 * capL d k z.1 (X (z.1^2)) <
      capQ d k z.2 + z.1^2 * capL d k z.1 z.2

end FlatteningBorderRank.RealExample
end
end
