module

public import FlatteningBorderRank.Algebra.GapEstimate

/-! # Limiting profiles of arbitrary bounded-weight sums -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {B : ℝ} {ι : Type*} {l : Filter ι}
  {A t : ι → ℝ} {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}
  {u : ι → Fin d → Circle} {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ}
  {U : Fin d → Circle} {β : Fin k → ℝ} {X : Fin k → Fin d → ℝ}

/-- Simultaneous convergence along a refinement of the original filter. -/
structure GapConvergence (l : Filter ι) (c : ℂ) (A t : ι → ℝ)
    (w : ι → Fin k → ℝ) (v : ι → Fin k → Fin d → Circle) (u : ι → Fin d → Circle)
    (b : ι → Fin k → ℝ) (x : ι → Fin k → Fin d → ℝ)
    (U : Fin d → Circle) (β : Fin k → ℝ) (X : Fin k → Fin d → ℝ) : Prop where
  pos : ∀ᶠ n in l, 0 < t n
  charts : ∀ᶠ n in l, GapChart c (A n) (t n) (w n) (v n) (u n) (b n) (x n)
  scale : Tendsto t l (𝓝 0)
  frames : Tendsto u l (𝓝 U)
  weights : Tendsto b l (𝓝 β)
  nodes : Tendsto x l (𝓝 X)
  bound : ∀ j, |β j| ≤ 1

theorem GapConvergence.estimate (h : GapConvergence l c A t w v u b x U β X) :
    Tendsto (fun n => gapEstimate c (t n) (u n) (b n) (x n)) l (𝓝 (gapEstimate c 0 U β X)) := by
  have ht := h.scale.prodMk_nhds (h.frames.prodMk_nhds (h.weights.prodMk_nhds h.nodes))
  have he := ((gapEstimate_cont (d := d) (k := k) c).tendsto (0,U,β,X)).comp ht
  exact he

theorem GapConvergence.center [l.NeBot] (h : GapConvergence l c A t w v u b x U β X)
    (i : Fin d) : ∑ j, X j i = 0 := by
  have hh (j) : Tendsto (fun n => x n j i / (1 + (t n * x n j i)^2)) l (𝓝 (X j i)) := by
    have hi := (h.nodes.apply_nhds j).apply_nhds i
    simpa using! hi.div (((h.scale.mul hi).pow 2).const_add 1) (by simp)
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum univ (fun j _ => hh j))
    tendsto_const_nhds (h.charts.mono fun _ hn => hn.2.1 i)

theorem GapConvergence.ratio (h : GapConvergence l c A t w v u b x U β X) (j : Fin k) :
    Tendsto (fun n => |w n j| / (A n * ‖c‖)) l (𝓝 |β j|) := by
  have hr (i) : Tendsto (fun n => Real.sqrt (1 + (t n * x n j i)^2)) l (𝓝 1) := by
    simpa using (((h.scale.mul ((h.nodes.apply_nhds j).apply_nhds i)).pow 2).const_add 1).sqrt
  have ht := (h.weights.apply_nhds j).abs.mul (tendsto_finsetProd univ (fun i _ => hr i))
  rw [prod_const_one, mul_one] at ht
  exact ht.congr' (h.charts.mono fun _ hn => (hn.2.2 j).symm)

theorem GapConvergence.discrepancies (h : GapConvergence l c A t w v u b x U β X)
    (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) / t n ^ 2 ≤ B) :
    Tendsto (fun n => (∑ S ∈ univ.filter (fun S : Finset (Fin d) => S.card < k),
        (gapCoord c (u n) (weightedSum (w n) (v n)) S - gapPhase c (u n) S.card) ^ 2) +
        gapPhase c (u n) k ^ 2 / 2) l (𝓝 0) := by
  have ht := (h.scale.pow 2).mul (tendsto_const_nhds (x := B) |>.sub h.estimate)
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun n =>
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) ?_ ht
  filter_upwards [he, h.pos, h.charts] with n hen htn hcn
  rw [div_le_iff₀ (by positivity)] at hen
  linarith only [hen, hcn.estimate htn (by omega) hkd hc]

theorem GapConvergence.matches [l.NeBot] (h : GapConvergence l c A t w v u b x U β X)
    (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) / t n ^ 2 ≤ B) :
    |gapPhase c U (k-1)| = 1 ∧ Matches β X (gapPhase c U (k-1)) := by
  have ht := h.discrepancies hk hkd hc he
  have hp (m) : Tendsto (fun n => gapPhase c (u n) m) l (𝓝 (gapPhase c U m)) :=
    ((gapPhase_cont c m).tendsto _).comp h.frames
  constructor
  · have hz : Tendsto (fun n => gapPhase c (u n) k ^ 2 / 2) l (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun _ => le_add_of_nonneg_left
          (sum_nonneg fun _ _ => sq_nonneg _)) ht
    have h0 := tendsto_nhds_unique (((hp k).pow 2).div_const 2) hz
    have hh := gapPhase_pair hc U (k-1)
    rw [Nat.sub_add_cancel (by omega)] at hh
    have ha : gapPhase c U (k-1) ^ 2 = 1 := by linarith only [h0, hh]
    rw [← Real.sqrt_sq_eq_abs, ha, Real.sqrt_one]
  intro S hS
  have hl : Tendsto (fun n =>
      (gapCoord c (u n) (weightedSum (w n) (v n)) S - gapPhase c (u n) S.card) ^ 2) l
      (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ ht
    refine Eventually.of_forall fun n => le_add_of_le_of_nonneg ?_ (by positivity)
    exact single_le_sum (s := univ.filter (fun S : Finset (Fin d) => S.card < k)) (a := S)
      (f := fun T => (gapCoord c (u n) (weightedSum (w n) (v n)) T - gapPhase c (u n) T.card)^2)
      (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨mem_univ _, hS⟩)
  have hco : Tendsto (fun n => gapCoord c (u n) (weightedSum (w n) (v n)) S) l
      (𝓝 (gapPhase c U S.card)) := by
    have hs := hl.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hs
    have h0 := tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using hs :
        Tendsto (fun n => ‖gapCoord c (u n) (weightedSum (w n) (v n)) S -
          gapPhase c (u n) S.card‖) l (𝓝 0))
    simpa using h0.add (hp S.card)
  have hm : Tendsto (fun n => mixedMoment (b n) (x n) S) l (𝓝 (mixedMoment β X S)) :=
    ((mixedMoment_cont S).tendsto _).comp (h.weights.prodMk_nhds h.nodes)
  have ha := tendsto_nhds_unique_of_eventuallyEq hm ((h.scale.pow (k-1-S.card)).mul hco)
    (show _ =ᶠ[l] _ from (h.charts.and h.pos).mono fun n hn => hn.1.lower_coord hn.2 hS)
  rw [ha]
  split
  next h' => rw [h', Nat.sub_self, pow_zero, one_mul]
  next h' => rw [zero_pow (by omega), zero_mul]

theorem gap_chart_limit [l.NeBot] (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hA : Tendsto A l atTop) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (hB : 0 ≤ B)
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) / gapScale k (A n) ^ 2 ≤ B) :
    ∃ (f : Filter ι) (u : ι → Fin d → Circle) (b : ι → Fin k → ℝ)
        (x : ι → Fin k → Fin d → ℝ) (U : Fin d → Circle) (β : Fin k → ℝ)
        (X : Fin k → Fin d → ℝ), f ≤ l ∧ f.NeBot ∧
      GapConvergence f c A (gapScale k ∘ A) w v u b x U β X := by
  let t := gapScale k ∘ A
  have ht : Tendsto t l (𝓝 0) := (gapScale_tendsto hk).comp hA
  have ha : ∀ᶠ n in l, 0 < A n := hA.eventually (eventually_gt_atTop _)
  have hs : ∀ᶠ n in l, 8 * B * t n ^ 2 ≤ 1 / 2 :=
    (((ht.pow 2).const_mul (8*B)).eventually_lt_const (by norm_num : 8*B*0^2 < 1/2)).mono
      fun _ hn => hn.le
  have h : ∀ᶠ n in l, ∃ (u : Fin d → Circle) (b : Fin k → ℝ) (x : Fin k → Fin d → ℝ),
      (∀ j, |b j| ≤ 1) ∧ (∀ j i, |x j i| ≤ Real.sqrt (16 * B)) ∧
        GapChart c (A n) (t n) (w n) (v n) u b x := by
    filter_upwards [ha, hw, he, hs] with n hn hnw hne hns
    exact chart_exists hk hkd hc hn rfl hB hns (w n) (v n) hnw hne
  obtain ⟨s, hsl, h⟩ := h.exists_mem
  choose! u b x hb hx hh using h
  let W := {z : Fin k → ℝ | ∀ j, z j ∈ Set.Icc (-1) 1}
  let D := Real.sqrt (16 * B)
  let Z := {z : Fin k → Fin d → ℝ | ∀ j i, z j i ∈ Set.Icc (-D) D}
  let S := (Set.univ : Set (Fin d → Circle)) ×ˢ W ×ˢ Z
  have hW : IsCompact W := isCompact_pi_infinite fun _ => isCompact_Icc
  have hZ : IsCompact Z := isCompact_pi_infinite fun _ =>
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hS : IsCompact S := isCompact_univ.prod (hW.prod hZ)
  have hmem : map (fun n => (u n, b n, x n)) l ≤ 𝓟 S := by
    rw [le_principal_iff, Filter.mem_map]
    exact mem_of_superset hsl fun n hn =>
      ⟨Set.mem_univ _, (fun j => abs_le.mp (hb n hn j)), fun j i => abs_le.mp (hx n hn j i)⟩
  obtain ⟨⟨U,β,X⟩,hβ,hp⟩ := hS.exists_mapClusterPt hmem
  obtain ⟨f, hfl, hf⟩ := mapClusterPt_iff_ultrafilter.mp hp
  refine ⟨f, u, b, x, U, β, X, hfl, inferInstance, ?_, ?_, ht.mono_left hfl,
    hf.fst_nhds, hf.snd_nhds.fst_nhds, hf.snd_nhds.snd_nhds, fun j => abs_le.mpr (hβ.2.1 j)⟩
  · exact (ha.filter_mono hfl).mono fun _ hn => gapScale_pos k hn
  · exact (show ∀ᶠ n in l, n ∈ s from hsl).filter_mono hfl |>.mono hh

/-- Every family with bounded rescaled excess has a limiting node tuple
after refinement. Its squared length controls the excess, and its nodal
derivatives fix all the normalized weights. -/
theorem gap_profile [l.NeBot] (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hA : Tendsto A l atTop) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (hB : 0 ≤ B)
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) / gapScale k (A n) ^ 2 ≤ B) :
    ∃ (f : Filter ι) (y : Fin k → ℝ), f ≤ l ∧ f.NeBot ∧
      (∑ j, y j = 0) ∧ (∀ j, 1 ≤ |nodeDen y j|) ∧
      (∀ j, Tendsto (fun n => |w n j| / (A n * ‖c‖)) f (𝓝 (1 / |nodeDen y j|))) ∧
      ∀ D : ℝ, (∀ᶠ n in f, gapError c k (weightedSum (w n) (v n)) / gapScale k (A n) ^ 2 ≤ D) →
        ↑(d.choose (k+1)) * (∑ j, y j ^ 2) ≤ D := by
  obtain ⟨f,u,b,x,U,β,X,hfl,hn,h⟩ := gap_chart_limit hk hkd hc hA hw hB he
  obtain ⟨hs,hm⟩ := h.matches hk hkd hc (he.filter_mono hfl)
  obtain ⟨y,hy,hp,hx,hb⟩ := hm.nodes hs (by omega) hkd.le h.center h.bound
  refine ⟨f, y, hfl, hn, hy, hp, ?_, ?_⟩
  · intro j
    have hr := h.ratio j
    rw [hb, abs_mul, hs, one_mul, abs_inv, ← one_div] at hr
    exact hr
  · intro D hD
    rw [← gapEstimate_zero hk hy hp hx hb hs]
    refine le_of_tendsto h.estimate ?_
    filter_upwards [hD, h.charts, h.pos] with n hne hnc hnt
    exact (hnc.estimate_le hnt (by omega) hkd hc).trans hne

end FlatteningBorderRank.RealExample
end
end
