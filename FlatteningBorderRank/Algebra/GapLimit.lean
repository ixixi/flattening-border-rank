module

public import FlatteningBorderRank.Algebra.GapProfile
public import FlatteningBorderRank.Algebra.GapUpper
public import FlatteningBorderRank.Algebra.GapOdd

/-! # Sharp coefficient asymptotics and the limiting absolute weights -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Filter Topology

variable {d k : ℕ} {c : ℂ}

/-- Lower bound with no symmetry assumption on the summands. -/
theorem gap_lower (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) {B : ℝ}
    (hB : B < ↑(d.choose (k+1)) * V k) :
    ∀ᶠ A in atTop, B < gap d k c A / gapScale k A ^ 2 := by
  by_contra h
  let S := {A : ℝ | ¬ B < gap d k c A / gapScale k A ^ 2}
  let l : Filter ℝ := atTop ⊓ 𝓟 S
  have hn : l.NeBot := frequently_iff_neBot.mp (not_eventually.mp h)
  have hA : Tendsto id l atTop := tendsto_id.mono_left inf_le_left
  have ha : ∀ᶠ A in l, 0 ≤ A := hA.eventually (eventually_ge_atTop _)
  have hs : ∀ᶠ A in l, A ∈ S :=
    (eventually_principal.mpr fun _ h' => h').filter_mono inf_le_right
  choose! w v hw hv using fun A => gap_attained d k c (A := A)
  have hw' : ∀ᶠ A in l, ∀ j, |w A j| ≤ id A * ‖c‖ := ha.mono hw
  have he : ∀ᶠ A in l, gapError c k (weightedSum (w A) (v A)) / gapScale k (id A) ^ 2 ≤ B := by
    filter_upwards [ha, hs] with A h₁ h₂
    rw [hv A h₁]
    exact le_of_not_gt h₂
  obtain ⟨f,y,hfl,_,hy,hp,_,hbound⟩ := gap_profile hk hkd hc hA hw' (le_max_right B 0)
    (he.mono fun _ h' => h'.trans (le_max_left _ _))
  exact hB.not_ge ((mul_le_mul_of_nonneg_left (V_le hk hy hp) (Nat.cast_nonneg _)).trans
    (hbound B (he.filter_mono hfl)))

theorem gap_scaled_limits (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    Tendsto (fun A => gap d k c A / gapScale k A ^ 2) atTop
      (𝓝 (↑(d.choose (k+1)) * V k)) ∧
    Tendsto (fun A => symGap d k c A / gapScale k A ^ 2) atTop
      (𝓝 (↑(d.choose (k+1)) * V k)) := by
  have he : ∀ᶠ A in atTop, gap d k c A / gapScale k A ^ 2 ≤
      symGap d k c A / gapScale k A ^ 2 := by
    filter_upwards [eventually_ge_atTop 0] with A hA
    exact div_le_div_of_nonneg_right (gap_le_symGap d k c hA) (sq_nonneg _)
  refine ⟨tendsto_order.mpr ⟨fun _ h => gap_lower hk hkd hc h, ?_⟩,
    tendsto_order.mpr ⟨?_, fun _ h => symGap_upper hk hkd hc h⟩⟩
  · intro B hB
    filter_upwards [he, symGap_upper hk hkd hc hB] with A h₁ h₂
    exact h₁.trans_lt h₂
  · intro B hB
    filter_upwards [he, gap_lower hk hkd hc hB] with A h₁ h₂
    exact h₂.trans_le h₁

/-- Exact leading coefficient for the unrestricted real problem. -/
theorem gap_limit (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    Tendsto (fun A : ℝ => A ^ ((2 : ℝ) / ↑(k-1)) * gap d k c A) atTop
      (𝓝 (↑(d.choose (k+1)) * V k)) := by
  apply (gap_scaled_limits hk hkd hc).1.congr'
  filter_upwards [eventually_gt_atTop 0] with A hA
  exact gapScale_sq k hA _

/-- Restriction to real signed symmetric powers preserves the leading coefficient. -/
theorem symGap_limit (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    Tendsto (fun A : ℝ => A ^ ((2 : ℝ) / ↑(k-1)) * symGap d k c A) atTop
      (𝓝 (↑(d.choose (k+1)) * V k)) := by
  apply (gap_scaled_limits hk hkd hc).2.congr'
  filter_upwards [eventually_gt_atTop 0] with A hA
  exact gapScale_sq k hA _

end FlatteningBorderRank.RealExample
end
end
