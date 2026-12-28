module

public import FlatteningBorderRank.Algebra.CapAligned
public import FlatteningBorderRank.Algebra.GapLimit

/-! # Compactness with oriented factors -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

section
variable {d k : ℕ} {c : ℂ} {A t : ℝ}
  {w : Fin k → ℝ} {v : Fin k → Fin d → Circle} {u : Fin d → Circle}
  {b : Fin k → ℝ} {x : Fin k → Fin d → ℝ}

/-- The signed chart is attached to the given decomposition term by term. -/
structure CapSlopes (c : ℂ) (A t : ℝ) (w : Fin k → ℝ) (v : Fin k → Fin d → Circle)
    (u : Fin d → Circle) (b : Fin k → ℝ) (x : Fin k → Fin d → ℝ) : Prop where
  slope : ∀ j i, across (u i) (v j i) = along (u i) (v j i) * (t*x j i)
  weight : ∀ j, b j = w j / (A * ‖c‖) * ∏ i, along (u i) (v j i)

theorem CapSlopes.coord (h : CapSlopes c A t w v u b x) (ha : t^(k-1) = A⁻¹)
    (S : Finset (Fin d)) : t^(k-1) * gapCoord c u (weightedSum w v) S =
      t^S.card * mixedMoment b x S := by
  rw [gapCoord_weighted, ha, mixedMoment, sum_div, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hh (i) : (if i ∈ S then across (u i) (v j i) else along (u i) (v j i)) =
      along (u i) (v j i) * (if i ∈ S then t*x j i else 1) := by
    split
    · exact h.slope _ _
    · exact (mul_one _).symm
  have hF : univ.filter (fun i => i ∈ S) = S := by ext; simp
  simp only [hh, prod_mul_distrib, ← prod_filter, hF, prod_const, h.weight]
  ring

theorem CapSlopes.length (h : CapSlopes c A t w v u b x) (j : Fin k) (i : Fin d) :
    |along (u i) (v j i)| * Real.sqrt (1 + (t * x j i)^2) = 1 := by
  refine (sq_eq_sq₀ (by positivity) zero_le_one).mp ?_
  rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), mul_add, mul_one, ← mul_pow,
    ← h.slope, along_across_sq, one_pow]

theorem CapSlopes.ratio (h : CapSlopes c A t w v u b x) (hA : 0 < A) (hc : c ≠ 0)
    (j : Fin k) : |w j| / (A * ‖c‖) = |b j| * ∏ i, Real.sqrt (1 + (t * x j i)^2) := by
  rw [h.weight, abs_mul, abs_div, abs_of_pos (mul_pos hA (norm_pos_iff.mpr hc)), abs_prod,
    mul_assoc, ← prod_mul_distrib]
  simp only [h.length, prod_const_one, mul_one]

/-- Choose signs implicitly through the along-components, retaining the
individual slope equations in addition to the chart identities. -/
theorem capRawChart (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) (hA : 0 < A)
    (ht : t = gapScale k A) {B : ℝ} (hB : 0 ≤ B) (hs : 8 * B * t ^ 2 ≤ 1 / 2)
    (hw : ∀ j, |w j| ≤ A * ‖c‖) (hδ : gapError c k (weightedSum w v) / t ^ 2 ≤ B) :
    ∃ (u : Fin d → Circle) (b : Fin k → ℝ) (x : Fin k → Fin d → ℝ),
      (∀ j, |b j| ≤ 1) ∧ (∀ j i, |x j i| ≤ Real.sqrt (16 * B)) ∧
      GapChart c A t w v u b x ∧ CapSlopes c A t w v u b x := by
  have hp : 0 < t := ht.symm ▸ gapScale_pos _ hA
  have hg : (1 : ℝ) ≤ (d-2).choose (k-1) := by
    exact_mod_cast Nat.choose_pos (show k-1 ≤ d-2 by omega)
  have hr (i j l) : across (v j i) (v l i) ^ 2 ≤ 4 * (B * t ^ 2) :=
    (le_mul_of_one_le_right (sq_nonneg _) hg).trans
      (across_sq_le hk hkd hc w v (gapError_upper hc ((div_le_iff₀ (by positivity)).mp hδ)) i j l)
  choose u hu hv using fun i => row_frame (fun j => v j i)
  let a j i := along (u i) (v j i)
  let r j i := across (u i) (v j i)
  let x j i := r j i / (t * a j i)
  let b j := w j / (A * ‖c‖) * ∏ i, a j i
  have ha (j i) : r j i ^ 2 ≤ 8*B*t^2 :=
    (row_frame_bound (by omega) _ _ (hu i) (hv i) (hr i) j).trans_eq (by ring)
  have hl (j i) : 1 / 2 ≤ a j i ^ 2 := by
    have hh : a j i ^ 2 + r j i ^ 2 = 1 := along_across_sq _ _
    linarith only [hh, ha j i, hs]
  have hn (j i) : a j i ≠ 0 := by
    intro h
    have h' := hl j i
    norm_num [h] at h'
  have h : CapSlopes c A t w v u b x := by
    refine ⟨fun j i => ?_, fun _ => rfl⟩
    rw [mul_left_comm, ← mul_assoc]
    exact (mul_div_cancel₀ _ (mul_ne_zero hp.ne' (hn j i))).symm
  refine ⟨u,b,x,?_,?_,⟨h.coord (ht.symm ▸ gapScale_pow hk hA),?_,h.ratio hA hc⟩,h⟩
  · intro j
    have h1 : 1 ≤ ∏ i, Real.sqrt (1 + (t*x j i)^2) := by
      simpa only [prod_const_one] using Finset.prod_le_prod₀ (s := univ)
        (f := fun _ => (1 : ℝ)) (g := fun i => Real.sqrt (1 + (t*x j i)^2))
        (fun _ _ => zero_le_one) (fun i _ => Real.one_le_sqrt.mpr (by simp [sq_nonneg]))
    refine le_trans (le_mul_of_one_le_right (abs_nonneg _) h1) ?_
    rw [← h.ratio hA hc]
    exact (div_le_one (mul_pos hA (norm_pos_iff.mpr hc))).mpr (hw j)
  · intro j i
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, show x j i = _ from rfl, div_pow, div_le_iff₀
      (sq_pos_of_ne_zero (mul_ne_zero hp.ne' (hn j i))), mul_pow]
    linarith only [ha j i, mul_le_mul_of_nonneg_left (hl j i)
      (show 0 ≤ B * t ^ 2 by positivity)]
  · intro i
    refine Eq.trans (sum_congr rfl fun j _ => show x j i / _ =
      (along (u i) (v j i) * across (u i) (v j i)) / t from ?_) ?_
    · have hh := along_across_sq (u i) (v j i)
      rw [h.slope] at hh ⊢
      rw [div_eq_div_iff (by positivity) hp.ne']
      linear_combination -(t * x j i) * hh
    · rw [← sum_div, hu, zero_div]
end

variable {d k : ℕ} {c : ℂ} {ι : Type*} {l : Filter ι} {A t : ι → ℝ}
  {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}
  {u : ι → Fin d → Circle} {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ}
  {U : Fin d → Circle} {β y : Fin k → ℝ}

theorem capRawLimit [l.NeBot] {B : ℝ} (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hA : Tendsto A l atTop) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (hB : 0 ≤ B)
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) / gapScale k (A n) ^ 2 ≤ B) :
    ∃ (f : Filter ι) (u : ι → Fin d → Circle) (b : ι → Fin k → ℝ)
        (x : ι → Fin k → Fin d → ℝ) (U : Fin d → Circle) (β : Fin k → ℝ)
        (X : Fin k → Fin d → ℝ), f ≤ l ∧ f.NeBot ∧
      GapConvergence f c A (gapScale k ∘ A) w v u b x U β X ∧
      ∀ᶠ n in f, CapSlopes c (A n) (gapScale k (A n)) (w n) (v n) (u n) (b n) (x n) := by
  let t := gapScale k ∘ A
  have ht : Tendsto t l (𝓝 0) := (gapScale_tendsto hk).comp hA
  have ha : ∀ᶠ n in l, 0 < A n := hA.eventually (eventually_gt_atTop _)
  have hs : ∀ᶠ n in l, 8 * B * t n ^ 2 ≤ 1 / 2 :=
    (((ht.pow 2).const_mul (8*B)).eventually_lt_const (by norm_num : 8*B*0^2 < 1/2)).mono
      fun _ hn => hn.le
  have h : ∀ᶠ n in l, ∃ (u : Fin d → Circle) (b : Fin k → ℝ) (x : Fin k → Fin d → ℝ),
      (∀ j, |b j| ≤ 1) ∧ (∀ j i, |x j i| ≤ Real.sqrt (16 * B)) ∧
        GapChart c (A n) (t n) (w n) (v n) u b x ∧
        CapSlopes c (A n) (t n) (w n) (v n) u b x := by
    filter_upwards [ha, hw, he, hs] with n hn hnw hne hns
    exact capRawChart hk hkd hc hn rfl hB hns hnw hne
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
  refine ⟨f, u, b, x, U, β, X, hfl, inferInstance, ⟨?_, ?_, ht.mono_left hfl,
    hf.fst_nhds, hf.snd_nhds.fst_nhds, hf.snd_nhds.snd_nhds, fun j => abs_le.mpr (hβ.2.1 j)⟩, ?_⟩
  · exact (ha.filter_mono hfl).mono fun _ hn => gapScale_pos k hn
  · exact (show ∀ᶠ n in l, n ∈ s from hsl).filter_mono hfl |>.mono fun n hn => (hh n hn).1
  · exact (show ∀ᶠ n in l, n ∈ s from hsl).filter_mono hfl |>.mono fun n hn => (hh n hn).2


/-- A minimizer has the optimal limiting node profile, including the
orientation of the signed coefficients. -/
theorem capOptimalLimit [l.NeBot] (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hA : Tendsto A l atTop) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) = gap d k c (A n)) :
    ∃ (f : Filter ι) (e : Equiv.Perm (Fin k)) (u : ι → Fin d → Circle)
      (b : ι → Fin k → ℝ) (x : ι → Fin k → Fin d → ℝ) (U : Fin d → Circle)
      (β y : Fin k → ℝ), f ≤ l ∧ f.NeBot ∧
      GapConvergence f c A (gapScale k ∘ A) w v u b x U β (fun j _ => y j) ∧
      (∀ᶠ n in f, CapSlopes c (A n) (gapScale k (A n)) (w n) (v n) (u n) (b n) (x n)) ∧
      |gapPhase c U (k-1)| = 1 ∧ (∀ j, y (e j) = optNodes k j) ∧
      (∀ j, β (e j) = gapPhase c U (k-1) * (nodeDen (optNodes k) j)⁻¹) ∧
      (∑ j, y j = 0) ∧ (∀ j, 1 ≤ |nodeDen y j|) ∧
      Matches β (fun j (_ : Fin d) => y j) (gapPhase c U (k-1)) := by
  let C := (d.choose (k+1) : ℝ) * V k
  have hp : (0 : ℝ) < ↑(d.choose (k+1)) := Nat.cast_pos.mpr (Nat.choose_pos hkd)
  have hC : 0 < C := mul_pos hp (V_pos hk)
  have ht : Tendsto (fun n => gapError c k (weightedSum (w n) (v n)) / gapScale k (A n)^2)
      l (𝓝 C) := ((gap_scaled_limits hk hkd hc).1.comp hA).congr'
        (he.mono fun _ h => congrArg (· / _) h.symm)
  have hB := (ht.eventually_lt_const (show C < C+1 by linarith)).mono fun _ h => h.le
  obtain ⟨f,u,b,x,U,β,X,hfl,hf,h,hs⟩ := capRawLimit hk hkd hc hA hw (by positivity) hB
  obtain ⟨ha,hm⟩ := h.matches hk hkd hc (hB.filter_mono hfl)
  obtain ⟨y,hy,hd,hx,hb⟩ := hm.nodes ha (by omega) hkd.le h.center h.bound
  have hv : (∑ j, y j ^ 2) = V k := by
    refine le_antisymm ((mul_le_mul_iff_right₀ hp).mp ?_) (V_le hk hy hd)
    rw [← gapEstimate_zero hk hy hd hx hb ha]
    refine le_of_tendsto_of_tendsto h.estimate (ht.mono_left hfl) ?_
    filter_upwards [h.charts, h.pos] with n hn htn
    exact hn.estimate_le htn (by omega) hkd hc
  obtain ⟨e,hy'⟩ := optNodes_perm hk hy hd hv
  have hX : X = fun j _ => y j := funext fun j => funext (hx j)
  subst X
  refine ⟨f,e.symm,u,b,x,U,β,y,hfl,hf,h,hs,ha,?_,?_,hy,hd,hm⟩
  · intro j
    rw [hy', e.apply_symm_apply]
  · intro j
    rw [hb, show y = fun s => optNodes k (e s) from funext hy', nodeDen_perm,
      e.apply_symm_apply]

end FlatteningBorderRank.RealExample
end
end
