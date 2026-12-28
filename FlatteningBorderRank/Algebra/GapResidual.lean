module

public import FlatteningBorderRank.Algebra.GapFeasible

/-! # The low layers and the centering error -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

open SimApprox

variable {d k : ℕ} {c : ℂ} {B : ℝ} {ι : Type*} {l : Filter ι}
  {A t s : ι → ℝ} {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}
  {u : ι → Fin d → Circle} {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ}
  {U : Fin d → Circle} {β : Fin k → ℝ} {X : Fin k → Fin d → ℝ}

/-- The residual includes the phase penalty left after completing the square. -/
def gapResidual (c : ℂ) (k : ℕ) (u : Fin d → Circle) (Y : Arr ℝ (format d)) : ℝ :=
  Real.sqrt ((∑ S ∈ univ.filter (fun S : Finset (Fin d) => S.card < k),
    (gapCoord c u Y S - gapPhase c u S.card) ^ 2) + gapPhase c u k ^ 2 / 2)

theorem gapResidual_sq (c : ℂ) (k : ℕ) (u : Fin d → Circle) (Y : Arr ℝ (format d)) :
    gapResidual c k u Y ^ 2 = (∑ S ∈ univ.filter (fun S : Finset (Fin d) => S.card < k),
      (gapCoord c u Y S - gapPhase c u S.card) ^ 2) + gapPhase c u k ^ 2 / 2 :=
  Real.sq_sqrt (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

namespace GapConvergence

theorem weight_bound (h : GapConvergence l c A t w v u b x U β X) (hc : c ≠ 0)
    (ha : ∀ᶠ n in l, 0 < A n) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖) :
    ∀ᶠ n in l, ∀ j, |b n j| ≤ 1 := by
  filter_upwards [ha, hw, h.charts] with n han hwn hn j
  have h₁ : |w n j| / (A n * ‖c‖) ≤ 1 :=
    (div_le_one (mul_pos han (norm_pos_iff.mpr hc))).mpr (hwn j)
  rw [hn.2.2 j] at h₁
  refine (le_mul_of_one_le_right (abs_nonneg _) (one_le_prod₀ ?_)).trans h₁
  intro i _
  apply Real.le_sqrt_of_sq_le
  rw [one_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem row_sum (h : GapConvergence l c A t w v u b x U β X)
    (ht : GapCongr l s (fun n => t n ^ 2) (fun _ => 0)) (i : Fin d) :
    GapCongr l s (fun n => ∑ j, x n j i) (fun _ => 0) := by
  have hi (j) : GapCongr l s (fun n => x n j i - x n j i / (1 + (t n * x n j i)^2))
      (fun _ => 0) := by
    have hx := (h.nodes.apply_nhds j).apply_nhds i
    have he := (hx.pow 3).div (((h.scale.mul hx).pow 2).const_add 1) (by simp)
    refine (ht.mul (GapCongr.refl he)).congr (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun _ => zero_mul _)
    change t n ^ 2 * (x n j i ^ 3 / (1 + (t n * x n j i)^2)) = _
    have hn : 0 < 1 + (t n * x n j i)^2 := by positivity
    field_simp
    ring
  refine (GapCongr.sum univ fun j _ => hi j).congr ?_ ?_
  · filter_upwards [h.charts] with n hn
    simp only [sum_sub_distrib, hn.2.1 i, sub_zero]
  · exact Eventually.of_forall fun n => sum_const_zero

theorem low_layers (h : GapConvergence l c A t w v u b x U β X)
    (hk : 2 ≤ k) (hc : c ≠ 0) (hσ : |gapPhase c U (k-1)| = 1)
    (hs : Tendsto s l (𝓝 0))
    (he : ∀ n, gapResidual c k (u n) (weightedSum (w n) (v n)) ≤ s n)
    (ht : GapCongr l s (fun n => t n ^ 2) (fun _ => 0)) :
    MomentCongr l s b x (gapPhase c U (k-1)) ∧
    GapCongr l s (fun n => gapPhase c (u n) k) (fun _ => 0) ∧
    GapCongr l s (fun n => gapPhase c (u n) (k-1)) (fun _ => gapPhase c U (k-1)) := by
  have hp (m) : Tendsto (fun n => gapPhase c (u n) m) l (𝓝 (gapPhase c U m)) :=
    ((gapPhase_cont c m).tendsto _).comp h.frames
  have hs' : ∀ᶠ n in l, 0 ≤ s n :=
    Eventually.of_forall fun n => (Real.sqrt_nonneg _).trans (he n)
  have h₀ : GapCongr l s (fun n => gapPhase c (u n) k) (fun _ => 0) := by
    refine GapCongr.small hs 2 (Eventually.of_forall fun n => ?_) hs'
    have hn : 0 ≤ s n := (Real.sqrt_nonneg _).trans (he n)
    have hr : gapResidual c k (u n) (weightedSum (w n) (v n)) ^ 2 ≤ s n ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (he n) 2
    rw [gapResidual_sq] at hr
    apply abs_le_of_sq_le_sq _ (by positivity)
    linarith only [hr, sq_nonneg (s n), sum_nonneg (s := univ.filter
      (fun S : Finset (Fin d) => S.card < k)) fun S _ =>
        sq_nonneg (gapCoord c (u n) (weightedSum (w n) (v n)) S - gapPhase c (u n) S.card)]
  let σ := gapPhase c U (k-1)
  have h₁ : GapCongr l s (fun n => gapPhase c (u n) (k-1)) (fun _ => σ) := by
    have hn : σ ≠ 0 := abs_ne_zero.mp (hσ.trans_ne one_ne_zero)
    have hsq : σ^2 = 1 := by rw [← sq_abs, show |σ| = 1 from hσ, one_pow]
    have hsum := (hp (k-1)).add_const σ
    refine GapCongr.cancel (p := fun n => gapPhase c (u n) (k-1) + σ)
      ?_ hsum (show σ + σ ≠ 0 by exact (two_mul σ ▸ mul_ne_zero (by norm_num) hn))
    have ha := (GapCongr.refl (hp (k-1))).mul (GapCongr.const (l := l) (s := s) σ)
    refine (((GapCongr.const 1).sub (h₀.mul h₀)).add ha).congr
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    · have hh := gapPhase_pair hc (u n) (k-1)
      rw [Nat.sub_add_cancel (by omega)] at hh
      linarith only [hh]
    · linarith only [hsq]
  refine ⟨⟨fun j i => GapCongr.refl ((h.nodes.apply_nhds j).apply_nhds i), ?_⟩, h₀, h₁⟩
  intro S hS
  have hd : GapCongr l s (fun n => gapCoord c (u n) (weightedSum (w n) (v n)) S -
      gapPhase c (u n) S.card) (fun _ => 0) := by
    refine GapCongr.small hs 1 (Eventually.of_forall fun n => ?_) hs'
    rw [one_mul, ← Real.sqrt_sq_eq_abs]
    refine le_trans (Real.sqrt_le_sqrt (le_add_of_le_of_nonneg ?_ (by positivity))) (he n)
    exact single_le_sum (s := univ.filter (fun S : Finset (Fin d) => S.card < k)) (a := S)
      (f := fun T => (gapCoord c (u n) (weightedSum (w n) (v n)) T - gapPhase c (u n) T.card)^2)
      (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨mem_univ _, hS⟩)
  have hl : (fun n => t n ^ (k-1-S.card) * gapCoord c (u n) (weightedSum (w n) (v n)) S)
      =ᶠ[l] fun n => mixedMoment (b n) (x n) S :=
    (h.charts.and h.pos).mono fun _ hn => (hn.1.lower_coord hn.2 hS).symm
  by_cases htop : S.card = k-1
  · rw [ite_eq_left htop]
    have hg := hd.add (show GapCongr l s (fun n => gapPhase c (u n) S.card) (fun _ => σ)
      by rw [htop]; exact h₁)
    simp only [sub_add_cancel, zero_add] at hg
    simp only [htop, Nat.sub_self, pow_zero, one_mul] at hl
    exact hg.congr hl .rfl
  rw [ite_eq_right htop]
  by_cases hnext : S.card = k-2
  · have h₂ : GapCongr l s (fun n => gapPhase c (u n) S.card) (fun _ => 0) := by
      refine ((GapCongr.const 0).sub h₀).congr (Eventually.of_forall fun n => ?_)
        (Eventually.of_forall fun _ => sub_zero _)
      dsimp only
      rw [show k = S.card+2 by omega, gapPhase_two, zero_sub, neg_neg]
    have hg := (GapCongr.refl (h.scale.pow (k-1-S.card))).mul (hd.add h₂)
    simp only [sub_add_cancel, add_zero, mul_zero] at hg
    exact hg.congr hl .rfl
  have hg := ht.mul ((GapCongr.refl (h.scale.pow (k-1-S.card-2))).mul
    (hd.add (GapCongr.refl (hp S.card))))
  simp only [sub_add_cancel, zero_mul, ← mul_assoc, ← pow_add,
    show 2 + (k-1-S.card-2) = k-1-S.card by omega] at hg
  exact hg.congr hl .rfl

end GapConvergence
end FlatteningBorderRank.RealExample
end
end
