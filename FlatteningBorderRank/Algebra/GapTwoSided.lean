module

public import FlatteningBorderRank.Algebra.GapEstimateRate
public import FlatteningBorderRank.Algebra.GapRate

/-! # Fourth-order bounds for both coefficient-constrained minima -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

variable {d k : ℕ} {c : ℂ}

/-- Unrestricted products satisfy the same lower estimate as symmetric
powers. The constant and the threshold can depend on d, k and c. -/
theorem gap_lower_rate (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ A in atTop,
      gapScale k A ^ 2 * (↑(d.choose (k+1)) * V k) - D * gapScale k A ^ 4 ≤ gap d k c A := by
  let C := (d.choose (k+1) : ℝ) * V k
  by_contra h
  have hex (n : ℝ) : ∃ A : ℝ, max 1 n ≤ A ∧
      gap d k c A < gapScale k A ^ 2 * C - max 1 n * gapScale k A ^ 4 := by
    by_contra! hn
    exact h ⟨max 1 n, zero_lt_one.trans_le (le_max_left _ _),
      (eventually_ge_atTop (max 1 n)).mono hn⟩
  choose A ha hbad using hex
  have hA : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right _ _).trans (ha n)) tendsto_id
  have hp (n) : 0 < A n := zero_lt_one.trans_le ((le_max_left _ _).trans (ha n))
  choose w v hw hv using fun n => gap_attained d k c (hp n).le
  have he : ∀ᶠ n in atTop,
      gapError c k (weightedSum (w n) (v n)) / gapScale k (A n) ^ 2 ≤ C := by
    refine Eventually.of_forall fun n => ?_
    rw [hv, div_le_iff₀ (sq_pos_of_pos (gapScale_pos k (hp n))), mul_comm C]
    exact (hbad n).le.trans (sub_le_self _ (mul_nonneg
      (zero_le_one.trans (le_max_left _ _)) (by positivity)))
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (V_pos hk).le
  obtain ⟨f,u,b,x,U,β,X,hfl,_,hconv⟩ := gap_chart_limit hk hkd hc hA
    (Eventually.of_forall hw) hC he
  obtain ⟨D,_,hd⟩ := hconv.fourth_order hk hkd hc
    (Eventually.of_forall hp) (Eventually.of_forall hw) (he.filter_mono hfl)
  obtain ⟨n,hn,hDn⟩ := (hd.and ((eventually_gt_atTop D).filter_mono hfl)).exists
  rw [hv] at hn
  exact (hbad n).not_ge ((sub_le_sub_left (mul_le_mul_of_nonneg_right
    (hDn.le.trans (le_max_right _ _)) (by positivity : 0 ≤ gapScale k (A n) ^ 4)) _).trans hn)

/-- A single pair of fourth-order bounds for both minima. -/
theorem gap_two_sided_rate (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ A in atTop,
      gapScale k A ^ 2 * (↑(d.choose (k+1)) * V k) - D * gapScale k A ^ 4 ≤ gap d k c A ∧
      gap d k c A ≤ symGap d k c A ∧
      symGap d k c A ≤ gapScale k A ^ 2 * (↑(d.choose (k+1)) * V k) + D * gapScale k A ^ 4 := by
  obtain ⟨D₁,h₁,hl⟩ := gap_lower_rate hk hkd hc
  obtain ⟨D₂,_,hu⟩ := gap_upper_rate hk hkd hc
  refine ⟨max D₁ D₂, h₁.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hl,hu] with A hL hU
  have hp : 0 ≤ gapScale k A ^ 4 := by positivity
  exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hp) _).trans hL,
    hU.1, hU.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hp) _)⟩

/-- The same D works for both minima before and after rescaling. -/
theorem gap_scaled_rate (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ A in atTop,
      gapScale k A ^ 2 * (↑(d.choose (k+1)) * V k) - D * gapScale k A ^ 4 ≤ gap d k c A ∧
      gap d k c A ≤ symGap d k c A ∧
      symGap d k c A ≤ gapScale k A ^ 2 * (↑(d.choose (k+1)) * V k) + D * gapScale k A ^ 4 ∧
      |A ^ ((2 : ℝ) / ↑(k-1)) * gap d k c A - ↑(d.choose (k+1)) * V k| ≤
        D * A ^ (-((2 : ℝ) / ↑(k-1))) ∧
      |A ^ ((2 : ℝ) / ↑(k-1)) * symGap d k c A - ↑(d.choose (k+1)) * V k| ≤
        D * A ^ (-((2 : ℝ) / ↑(k-1))) := by
  obtain ⟨D,hD,h⟩ := gap_two_sided_rate hk hkd hc
  refine ⟨D,hD,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with A hbound hA
  obtain ⟨hl,hm,hu⟩ := hbound
  let C := (d.choose (k+1) : ℝ) * V k
  let t := gapScale k A
  have hp : 0 < t ^ 2 := sq_pos_of_pos (gapScale_pos k hA)
  have hr (G : ℝ) (hg : gap d k c A ≤ G) (hs : G ≤ symGap d k c A) :
      |G / t ^ 2 - C| ≤ D * t ^ 2 := by
    rw [abs_le, le_sub_iff_add_le, le_div_iff₀ hp, sub_le_iff_le_add, div_le_iff₀ hp]
    constructor
    · exact le_trans (by unfold t C; apply le_of_eq; ring) (hl.trans hg)
    · exact le_trans (hs.trans hu) (by unfold t C; apply le_of_eq; ring)
  have ht : gapScale k A ^ 2 = A ^ (-((2 : ℝ) / ↑(k-1))) := by
    have ha := gapScale_sq k hA 1
    rw [one_div, mul_one] at ha
    rw [Real.rpow_neg hA.le, ← ha, inv_inv]
  refine ⟨hl, hm, hu, ?_⟩
  rw [← gapScale_sq k hA, ← gapScale_sq k hA, ← ht]
  exact ⟨hr _ le_rfl hm, hr _ hm le_rfl⟩

end FlatteningBorderRank.RealExample
end
end
