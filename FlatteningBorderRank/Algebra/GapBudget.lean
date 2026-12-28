module

public import FlatteningBorderRank.Algebra.GapLimit
public import FlatteningBorderRank.Algebra.GapSmall
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Coefficient budgets for a prescribed excess -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology

variable {d k : ℕ} {c : ℂ} {F : ℝ → ℝ} {ε : ℝ}

private theorem gap_continuous_aux {U : Type} [TopologicalSpace U] [CompactSpace U]
    (Z : U → Fin k → Fin d → Circle) (hZ : Continuous Z) (c : ℂ) :
    ContinuousOn (fun A : ℝ => sInf {e : ℝ | ∃ (w : Fin k → ℝ) (z : U),
      (∀ j, |w j| ≤ A * ‖c‖) ∧ gapError c k (weightedSum w (Z z)) = e}) (Set.Ici 0) := by
  let W := {w : Fin k → ℝ | ∀ j, w j ∈ Set.Icc (-‖c‖) ‖c‖}
  let S := W ×ˢ (Set.univ : Set U)
  have hW : IsCompact W := isCompact_pi_infinite fun _ => isCompact_Icc
  have hS : IsCompact S := hW.prod isCompact_univ
  let g (A : ℝ) (x : (Fin k → ℝ) × U) :=
    gapError c k (weightedSum (fun j => A * x.1 j) (Z x.2))
  have hg : Continuous (Function.uncurry g) := by
    simp only [g, gapError, sqF, Pi.sub_apply, weightedSum]
    fun_prop
  apply (hS.continuous_sInf (f := g) hg).continuousOn.congr
  intro A hA
  change 0 ≤ A at hA
  apply congrArg sInf
  ext e
  constructor
  · rintro ⟨w,z,hw,rfl⟩
    rcases hA.eq_or_lt with rfl | h
    · have he : w = 0 := by
        funext j
        simpa using hw j
      exact ⟨(0,z), ⟨fun _ => ⟨neg_nonpos.mpr (norm_nonneg _), norm_nonneg _⟩, Set.mem_univ _⟩,
        by simp [g, he, Pi.zero_def]⟩
    · refine ⟨(fun j => w j / A,z), ⟨?_, Set.mem_univ _⟩, ?_⟩
      · intro j
        apply abs_le.mp
        rw [abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm]
        exact hw j
      simp [g, mul_div_cancel₀ _ h.ne']
  · rintro ⟨⟨w,z⟩, hx, rfl⟩
    refine ⟨fun j => A * w j, z, fun j => ?_, rfl⟩
    rw [abs_mul, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (hx.1 j)) hA

theorem gap_continuous (d k : ℕ) (c : ℂ) : ContinuousOn (gap d k c) (Set.Ici 0) :=
  gap_continuous_aux id continuous_id c

theorem symGap_continuous (d k : ℕ) (c : ℂ) : ContinuousOn (symGap d k c) (Set.Ici 0) :=
  gap_continuous_aux (fun (z : Fin k → Circle) j _ => z j) (by fun_prop) c

theorem gap_antitone (d k : ℕ) (c : ℂ) : AntitoneOn (gap d k c) (Set.Ici 0) := by
  intro A hA B hB h
  obtain ⟨w, z, hw, he⟩ := gap_attained d k c hA
  exact (gap_min d k c hB).2 ⟨w, z, fun j =>
    (hw j).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)), he⟩

theorem symGap_antitone (d k : ℕ) (c : ℂ) : AntitoneOn (symGap d k c) (Set.Ici 0) := by
  intro A hA B hB h
  obtain ⟨w, z, hw, he⟩ := (symGap_min d k c hA).1
  exact (symGap_min d k c hB).2 ⟨w, z, fun j =>
    (hw j).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)), he⟩

/-- The least nonnegative budget for a prescribed positive excess. -/
def leastCap (F : ℝ → ℝ) (ε : ℝ) : ℝ := sInf {A : ℝ | 0 ≤ A ∧ F A ≤ ε}

theorem leastCap_spec (hF : ContinuousOn F (Set.Ici 0)) (ht : Tendsto F atTop (𝓝 0))
    (hε : 0 < ε) : IsLeast {A : ℝ | 0 ≤ A ∧ F A ≤ ε} (leastCap F ε) := by
  obtain ⟨A, hA, he⟩ := ((eventually_ge_atTop 0).and (ht.eventually_lt_const hε)).exists
  exact (isClosed_Ici.isClosed_le hF (continuousOn_const (c := ε))).isLeast_csInf
    ⟨A, hA, he.le⟩ ⟨0, fun _ h => h.1⟩

theorem leastCap_exact (hF : ContinuousOn F (Set.Ici 0)) (ht : Tendsto F atTop (𝓝 0))
    (hε : 0 < ε) (hε' : ε ≤ F 0) : F (leastCap F ε) = ε := by
  have hs := leastCap_spec hF ht hε
  obtain ⟨B, hB, he⟩ := intermediate_value_Icc' hs.1.1
    (hF.mono Set.Icc_subset_Ici_self) (show ε ∈ Set.Icc (F (leastCap F ε)) (F 0) from
      ⟨hs.1.2, hε'⟩)
  rwa [le_antisymm (hs.2 ⟨hB.1,he.le⟩) hB.2]

theorem leastCap_tendsto (hF : ContinuousOn F (Set.Ici 0)) (ht : Tendsto F atTop (𝓝 0))
    (hm : AntitoneOn F (Set.Ici 0)) (hp : ∀ A, 0 ≤ A → 0 < F A) :
    Tendsto (leastCap F) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro A
  let B := max A 0
  have hb : 0 ≤ B := le_max_right _ _
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hp B hb))]
    with ε hε he
  have h := (leastCap_spec hF ht hε).1
  by_contra! hlt
  exact (le_trans (hm h.1 hb (hlt.le.trans (le_max_left A 0))) h.2).not_gt he

/-- Inverting the leading power law requires neither strict monotonicity
nor differentiation. The least feasible cap realizes equality near zero. -/
theorem leastCap_limit {p C : ℝ} (hp : 0 < p) (hC : 0 < C)
    (hF : ContinuousOn F (Set.Ici 0)) (hm : AntitoneOn F (Set.Ici 0))
    (hn : ∀ A, 0 ≤ A → 0 < F A)
    (hs : Tendsto (fun A => A ^ p * F A) atTop (𝓝 C)) :
    (∀ ε, 0 < ε → IsLeast {A : ℝ | 0 ≤ A ∧ F A ≤ ε} (leastCap F ε)) ∧
    Tendsto (fun ε => ε ^ p⁻¹ * leastCap F ε) (𝓝[>] 0) (𝓝 (C ^ p⁻¹)) := by
  have ht : Tendsto F atTop (𝓝 0) := by
    apply (hs.div_atTop (tendsto_rpow_atTop hp)).congr'
    filter_upwards [eventually_gt_atTop 0] with A hA
    exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hA _).ne'
  refine ⟨fun _ hε => leastCap_spec hF ht hε, ?_⟩
  have h := hs.comp (leastCap_tendsto hF ht hm hn)
  apply (h.rpow_const (p := p⁻¹) (Or.inl hC.ne')).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hn 0 le_rfl))]
    with ε hε he
  have hb := (leastCap_spec hF ht hε).1.1
  have he' : ε < F 0 := he
  dsimp only [Function.comp_apply]
  rw [ leastCap_exact hF ht hε he'.le,
    Real.mul_rpow (Real.rpow_nonneg hb p) (show 0 ≤ ε from le_of_lt hε),
    Real.rpow_rpow_inv hb hp.ne', mul_comm]

theorem gap_leastCap (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hF : F = gap d k c ∨ F = symGap d k c) :
    (∀ ε, 0 < ε → IsLeast {A : ℝ | 0 ≤ A ∧ F A ≤ ε} (leastCap F ε)) ∧
    Tendsto (fun ε => ε ^ ((↑(k-1) : ℝ) / 2) * leastCap F ε)
      (𝓝[>] 0) (𝓝 ((↑(d.choose (k+1)) * V k) ^ ((↑(k-1) : ℝ) / 2))) := by
  have h₁ : 0 < (↑(k-1) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : 0 < (↑(d.choose (k+1)) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkd)
  have h₃ := V_pos hk
  rw [show ((↑(k-1) : ℝ) / 2) = (2 / (↑(k-1) : ℝ))⁻¹ by rw [inv_div]]
  apply leastCap_limit (by positivity) (by positivity)
  · rcases hF with rfl | rfl
    · exact gap_continuous d k c
    · exact symGap_continuous d k c
  · rcases hF with rfl | rfl
    · exact gap_antitone d k c
    · exact symGap_antitone d k c
  · intro A hA
    rcases hF with rfl | rfl
    · exact gap_pos hk hkd hc hA
    · exact (gap_pos hk hkd hc hA).trans_le (gap_le_symGap d k c hA)
  · rcases hF with rfl | rfl
    · exact gap_limit hk hkd hc
    · exact symGap_limit hk hkd hc

/-- Halving a small excess multiplies the necessary budget by 2^((k−1)/2)
in the limit, for either choice of the admissible decompositions. -/
theorem gap_halving (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hF : F = gap d k c ∨ F = symGap d k c) :
    Tendsto (fun ε => leastCap F (ε/2) / leastCap F ε) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ ((↑(k-1) : ℝ) / 2))) := by
  let p := (↑(k-1) : ℝ) / 2
  let H := (↑(d.choose (k+1)) * V k) ^ p
  have h₂ : 0 < (↑(d.choose (k+1)) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkd)
  have hH : H ≠ 0 := (Real.rpow_pos_of_pos (mul_pos h₂ (V_pos hk)) p).ne'
  have h := (gap_leastCap hk hkd hc hF).2
  have ht : Tendsto (fun ε : ℝ => ε/2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.mono self_mem_nhdsWithin fun ε hε => div_pos hε (by norm_num)⟩
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (show Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0) from tendsto_id)).div_const (2 : ℝ)
  have hlim := ((h.comp ht).div h hH).const_mul ((2 : ℝ)^p)
  rw [div_self hH, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hε' := (Real.rpow_pos_of_pos he p).ne'
  have h2 := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) p).ne'
  change 2^p * ((ε/2)^p * leastCap F (ε/2) / (ε^p * leastCap F ε)) = _
  rw [Real.div_rpow he.le (by norm_num)]
  field_simp

theorem gap_halving_four (hd : 4 < d) (hc : c ≠ 0) :
    Tendsto (fun ε => leastCap (gap d 4 c) (ε/2) / leastCap (gap d 4 c) ε)
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ ((3 : ℝ) / 2))) := by
  simpa using gap_halving (by decide : 2 ≤ 4) hd hc (Or.inl rfl)

theorem gap_three_two (hc : c ≠ 0) :
    Tendsto (fun A : ℝ => A ^ 2 * gap 3 2 c A) atTop (𝓝 (1/2)) := by
  have h := gap_limit (by decide : 2 ≤ 2) (by decide : 2 < 3) hc
  norm_num [V_two, Nat.choose] at h
  exact h

end FlatteningBorderRank.RealExample
end
end
