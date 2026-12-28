module

public import FlatteningBorderRank.Algebra.GapResidual

/-! # Perturbing the high layers at the residual scale -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {B : ℝ} {ι : Type*} {l : Filter ι}
  {A t s : ι → ℝ} {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}
  {u : ι → Fin d → Circle} {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ}
  {U : Fin d → Circle} {β : Fin k → ℝ} {X : Fin k → Fin d → ℝ}

namespace GapConvergence

/-- At weight k+2 the phase is small. At higher weights the power of t
is at least two. Thus every coefficient can be replaced by its value at
the limiting frame and at t = 0. -/
theorem higher_phase (h : GapConvergence l c A t w v u b x U β X)
    (hk : 2 ≤ k) (ht : GapCongr l s (fun n => t n ^ 2) (fun _ => 0))
    (h₀ : GapCongr l s (fun n => gapPhase c (u n) k) (fun _ => 0))
    (h₁ : GapCongr l s (fun n => gapPhase c (u n) (k-1)) (fun _ => gapPhase c U (k-1)))
    {m : ℕ} (hm : k < m) :
    GapCongr l s (fun n => 2 * gapPhase c (u n) m * t n ^ (m-(k+1)))
      (fun _ => 2 * gapPhase c U m * (0 : ℝ) ^ (m-(k+1))) := by
  by_cases he : m = k+1
  · subst m
    have hg := (GapCongr.const 2).mul ((GapCongr.const 0).sub h₁)
    simp only [zero_sub, ← gapPhase_two, show k-1+2 = k+1 by omega] at hg
    simpa only [Nat.sub_self, pow_zero, mul_one] using hg
  rw [zero_pow (show m-(k+1) ≠ 0 by omega), mul_zero]
  by_cases he' : m = k+2
  · subst m
    have hg := ((GapCongr.const 2).mul ((GapCongr.const 0).sub h₀)).mul
      (GapCongr.refl (h.scale.pow (k+2-(k+1))))
    simpa only [gapPhase_two, zero_sub, neg_zero, mul_zero, zero_mul] using hg
  have hp : Tendsto (fun n => gapPhase c (u n) m) l (𝓝 (gapPhase c U m)) :=
    ((gapPhase_cont c m).tendsto _).comp h.frames
  have hg := ((GapCongr.const 2).mul (GapCongr.refl hp)).mul
    ((GapCongr.refl (h.scale.pow (m-(k+1)-2))).mul ht)
  simpa only [mul_zero, ← pow_add, show m-(k+1)-2+2 = m-(k+1) by omega] using hg

theorem compare_estimate (h : GapConvergence l c A t w v u b x U β X)
    (hk : 2 ≤ k) (ht : GapCongr l s (fun n => t n ^ 2) (fun _ => 0))
    (h₀ : GapCongr l s (fun n => gapPhase c (u n) k) (fun _ => 0))
    (h₁ : GapCongr l s (fun n => gapPhase c (u n) (k-1)) (fun _ => gapPhase c U (k-1)))
    {z : ι → Fin k → ℝ} (hz : ∀ n, ∑ j, z n j = 0)
    (hd : ∀ᶠ n in l, ∀ j, 1 ≤ |nodeDen (z n) j|)
    (hx : ∀ j i, GapCongr l s (fun n => x n j i) (fun n => z n j))
    (hb : ∀ j, GapCongr l s (fun n => b n j)
      (fun n => gapPhase c U (k-1) * (nodeDen (z n) j)⁻¹))
    (hσ : |gapPhase c U (k-1)| = 1) :
    GapCongr l s (fun n => gapEstimate c (t n) (u n) (b n) (x n))
      (fun n => ↑(d.choose (k+1)) * ∑ j, z n j ^ 2) := by
  let b' (n : ι) (j : Fin k) := gapPhase c U (k-1) * (nodeDen (z n) j)⁻¹
  let x' (n : ι) (j : Fin k) (_ : Fin d) := z n j
  have hm (S : Finset (Fin d)) :
      GapCongr l s (fun n => mixedMoment (b n) (x n) S)
        (fun n => mixedMoment (b' n) (x' n) S) :=
    GapCongr.sum univ fun j _ => (hb j).mul (GapCongr.prod S fun i _ => hx j i)
  have hhigh (S : Finset (Fin d)) : GapCongr l s
      (fun n => if k < S.card then
        2 * gapPhase c (u n) S.card * t n ^ (S.card-(k+1)) * mixedMoment (b n) (x n) S else 0)
      (fun n => if k < S.card then
        2 * gapPhase c U S.card * (0 : ℝ) ^ (S.card-(k+1)) * mixedMoment (b' n) (x' n) S else 0) := by
    by_cases hS : k < S.card
    · simp only [hS, ↓reduceIte]
      exact (h.higher_phase hk ht h₀ h₁ hS).mul (hm S)
    · simp only [hS, ↓reduceIte]
      exact GapCongr.const 0
  have heq (S : Finset (Fin d)) : GapCongr l s
      (fun n => if S.card = k then mixedMoment (b n) (x n) S else 0)
      (fun n => if S.card = k then mixedMoment (b' n) (x' n) S else 0) := by
    by_cases hS : S.card = k
    · simp only [hS, ↓reduceIte]
      exact hm S
    · simp only [hS, ↓reduceIte]
      exact GapCongr.const 0
  have hr := GapCongr.sum univ fun S _ => heq S
  have hg := ((GapCongr.const 0).sub (GapCongr.sum univ fun S _ => hhigh S)).sub
    ((GapCongr.const 2).mul (hr.mul hr))
  simp only [zero_sub, ← sq] at hg
  refine hg.congr .rfl ?_
  filter_upwards [hd] with n hn
  exact gapEstimate_zero (x := x' n) (b := b' n) hk (hz n) hn (fun _ _ => rfl) (fun _ => rfl) hσ

/-- A lower bound on a converging chart family. Neither the constant nor
the neighborhood is required to be uniform over charts. -/
theorem fourth_order [l.NeBot] (h : GapConvergence l c A t w v u b x U β X)
    (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (ha : ∀ᶠ n in l, 0 < A n) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) / t n ^ 2 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in l, t n ^ 2 * (↑(d.choose (k+1)) * V k) - D * t n ^ 4 ≤
      gapError c k (weightedSum (w n) (v n)) := by
  let e n := gapResidual c k (u n) (weightedSum (w n) (v n))
  let s n := e n + t n ^ 2
  have hs : Tendsto s l (𝓝 0) := by
    have hr := (h.discrepancies hk hkd hc he).sqrt.add (h.scale.pow 2)
    rw [Real.sqrt_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hr
    exact hr
  have hp : ∀ᶠ n in l, 0 ≤ s n :=
    Eventually.of_forall fun _ => add_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have ht : GapCongr l s (fun n => t n ^ 2) (fun _ => 0) := by
    refine GapCongr.small hs 1 (Eventually.of_forall fun n => ?_) hp
    rw [one_mul, abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hσ := (h.matches hk hkd hc he).1
  obtain ⟨hm,h₀,h₁⟩ := h.low_layers hk hc hσ hs (fun _ => le_add_of_nonneg_right (sq_nonneg _)) ht
  obtain ⟨z,hz,hd,hx,hb⟩ := hm.feasible hσ hk hkd.le hs hp
    (fun j => GapCongr.refl (h.weights.apply_nhds j)) (h.weight_bound hc ha hw) (h.row_sum ht)
  obtain ⟨L,hL,hbound⟩ := (h.compare_estimate hk ht h₀ h₁ hz hd hx hb hσ).symm.bound hp
  refine ⟨L + L^2 / 4, by positivity, ?_⟩
  filter_upwards [hbound, hd, h.charts, h.pos] with n hn hdn hcn htn
  have hv := mul_le_mul_of_nonneg_left (V_le hk (hz n) hdn)
    (Nat.cast_nonneg (α := ℝ) (d.choose (k+1)))
  have hlow : ↑(d.choose (k+1)) * V k - L * (e n + t n ^ 2) ≤
      gapEstimate c (t n) (u n) (b n) (x n) := by
    linarith only [hv, (le_abs_self _).trans hn]
  have hest := hcn.estimate htn (by omega) hkd hc
  rw [← gapResidual_sq] at hest
  linarith only [hest, mul_le_mul_of_nonneg_left hlow (sq_nonneg (t n)),
    sq_nonneg (e n - L * t n ^ 2 / 2)]

end GapConvergence
end FlatteningBorderRank.RealExample
end
end
