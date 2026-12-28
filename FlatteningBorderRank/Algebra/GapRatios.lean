module

public import FlatteningBorderRank.Algebra.GapLimit

/-! # The limiting multiset of normalized weights -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Filter Topology

variable {d k : ℕ} {c : ℂ} {ι : Type*} {l : Filter ι} {A : ι → ℝ}
  {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}

/-- The two constrained minima are asymptotically equivalent. -/
theorem symGap_ratio (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    Tendsto (fun A => symGap d k c A / gap d k c A) atTop (𝓝 1) := by
  have hp := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos hkd)) (V_pos hk)
  obtain ⟨hg,hs⟩ := gap_scaled_limits hk hkd hc
  have ht := hs.div hg hp.ne'
  rw [div_self hp.ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with A hA
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 (gapScale_pos k hA).ne') _ _

theorem gap_ratio_scaled (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hA : Tendsto A l atTop)
    (he : Tendsto (fun n => gapError c k (weightedSum (w n) (v n)) / gap d k c (A n)) l
      (𝓝 1)) :
    Tendsto (fun n => gapError c k (weightedSum (w n) (v n)) / gapScale k (A n) ^ 2) l
      (𝓝 (↑(d.choose (k+1)) * V k)) := by
  have ht := he.mul ((gap_scaled_limits hk hkd hc).1.comp hA)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [hA.eventually (eventually_ge_atTop 0)] with n hn
  rw [Function.comp_apply, ← mul_div_assoc, div_mul_cancel₀ _ (gap_pos hk hkd hc hn).ne']

/-- An optimal profile along a refinement, with a permutation independent
of the index on that refinement. -/
theorem gap_ratio_profile [l.NeBot] (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hA : Tendsto A l atTop) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (he : Tendsto (fun n => gapError c k (weightedSum (w n) (v n)) / gap d k c (A n)) l
      (𝓝 1)) :
    ∃ (f : Filter ι) (e : Equiv.Perm (Fin k)), f ≤ l ∧ f.NeBot ∧
      Tendsto (fun n j => |w n (e j)| / (A n * ‖c‖)) f
        (𝓝 (fun j => |nodeDen (optNodes k) j|⁻¹)) := by
  have ht := gap_ratio_scaled hk hkd hc hA he
  have hp : (0 : ℝ) < ↑(d.choose (k+1)) := Nat.cast_pos.mpr (Nat.choose_pos hkd)
  let C := (d.choose (k+1) : ℝ) * V k
  have hC : 0 < C := mul_pos hp (V_pos hk)
  have he' := ht.eventually_lt_const (show C < C + 1 by linarith)
  obtain ⟨f,y,hfl,hn,hy,hd,hr,hbound⟩ := gap_profile hk hkd hc hA hw
    (show 0 ≤ C + 1 by positivity) (he'.mono fun _ h => h.le)
  have hm : (∑ j, y j ^ 2) = V k := by
    refine le_antisymm ((mul_le_mul_iff_right₀ hp).mp ?_) (V_le hk hy hd)
    refine le_of_forall_gt_imp_ge_of_dense fun D hD => hbound D ?_
    exact ((ht.mono_left hfl).eventually_lt_const hD).mono fun _ h => h.le
  obtain ⟨e,hy'⟩ := optNodes_perm hk hy hd hm
  refine ⟨f, e.symm, hfl, hn, tendsto_pi_nhds.mpr fun j => ?_⟩
  have hd' : nodeDen y (e.symm j) = nodeDen (optNodes k) j := by
    rw [show y = fun s => optNodes k (e s) from funext hy', nodeDen_perm, e.apply_symm_apply]
  simpa only [hd', one_div] using hr (e.symm j)

/-- Convergence as a multiset, expressed by relabeling the terms at each
index. The hypothesis imposes no symmetry on the product factors. -/
theorem gap_weight_ratios (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hA : Tendsto A l atTop) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (he : Tendsto (fun n => gapError c k (weightedSum (w n) (v n)) / gap d k c (A n)) l
      (𝓝 1)) :
    ∃ e : ι → Equiv.Perm (Fin k), ∀ j,
      Tendsto (fun n => |w n (e n j)| / (A n * ‖c‖)) l
        (𝓝 |nodeDen (optNodes k) j|⁻¹) := by
  let z j := |nodeDen (optNodes k) j|⁻¹
  let r (n : ι) (e : Equiv.Perm (Fin k)) j := |w n (e j)| / (A n * ‖c‖)
  choose e _ hmin using fun n => Finset.exists_min_image Finset.univ
    (fun p => dist (r n p) z) Finset.univ_nonempty
  refine ⟨e, (tendsto_pi_nhds (f := fun n => r n (e n)) (g := z) (u := l)).mp ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra h
  let S := {n | ¬ dist (r n (e n)) z < ε}
  let g := l ⊓ 𝓟 S
  have hn : g.NeBot := frequently_iff_neBot.mp (not_eventually.mp h)
  have hgl : g ≤ l := inf_le_left
  have hs : ∀ᶠ n in g, n ∈ S :=
    (eventually_principal.mpr fun _ h' => h').filter_mono inf_le_right
  obtain ⟨f,p,hfg,_,hp⟩ := gap_ratio_profile hk hkd hc (hA.mono_left hgl)
    (hw.filter_mono hgl) (he.mono_left hgl)
  obtain ⟨n,hn,hn'⟩ := ((hs.filter_mono hfg).and (Metric.tendsto_nhds.mp hp ε hε)).exists
  exact hn ((hmin n p (Finset.mem_univ _)).trans_lt hn')

/-- For odd budgets, exactly the two endpoints approach half of the cap.
All interior terms approach the full cap. -/
theorem gap_weight_ratios_odd {m : ℕ} (hm : 2 ≤ m) (ho : Even m) (hmd : m+1 < d)
    (hc : c ≠ 0) {w : ι → Fin (m+1) → ℝ} {v : ι → Fin (m+1) → Fin d → Circle}
    (hA : Tendsto A l atTop) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (he : Tendsto (fun n => gapError c (m+1) (weightedSum (w n) (v n)) /
      gap d (m+1) c (A n)) l (𝓝 1)) :
    ∃ e : ι → Equiv.Perm (Fin (m+1)), ∀ j,
      Tendsto (fun n => |w n (e n j)| / (A n * ‖c‖)) l
        (𝓝 (if j = 0 ∨ j = Fin.last m then 1/2 else 1)) := by
  obtain ⟨e,hr⟩ := gap_weight_ratios (by omega) hmd hc hA hw he
  exact ⟨e, fun j => by rw [← optNodes_weight_odd hm ho j]; exact hr j⟩

end FlatteningBorderRank.RealExample
end
end
