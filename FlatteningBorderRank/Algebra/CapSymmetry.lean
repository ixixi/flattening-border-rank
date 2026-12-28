module

public import FlatteningBorderRank.Algebra.CapCentering

/-! # Exact symmetry at sufficiently large finite caps -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {ι : Type*} {l : Filter ι} {A t : ι → ℝ}
  {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}
  {u : ι → Fin d → Circle} {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ}
  {U : Fin d → Circle} {β y : Fin k → ℝ}

theorem capRotContinuous :
    Continuous (fun z : (Fin d → Circle) × Arr ℝ (format d) => rot (fun i => z.1 i) z.2) := by
  refine continuous_pi fun a => continuous_finsetSum _ fun b _ => Continuous.mul ?_ ?_
  · exact (continuous_apply _).comp continuous_snd
  · refine continuous_finsetProd _ fun i _ => ?_
    exact (frame_cont _ _).comp (circle_coe_cont.comp ((continuous_apply i).comp continuous_fst))

theorem capLimitTrunc {Y : ι → Arr ℝ (format d)} (hc : c ≠ 0)
    (hu : Tendsto u l (𝓝 U))
    (h : ∀ S, Tendsto (fun n => gapCoord c (u n) (Y n) S) l
      (𝓝 (if S.card < k then gapPhase c U S.card else 0))) :
    Tendsto Y l (𝓝 (trunc (fun i => U i) c k)) := by
  let X n := rot (fun i => u n i) (Y n)
  let Z := trunc (fun i => U i) c k
  have hx : Tendsto X l (𝓝 (rot (fun i => U i) Z)) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    obtain ⟨S,rfl⟩ := (gapWordEquiv d).surjective a
    have he := (h S).mul_const ‖c‖
    simpa only [X, Z, gapWordEquiv, Equiv.coe_fn_mk, rot_trunc (fun i => Circle.norm_coe (U i)),
      gapWord_weight, rot_T, gapCoord, gapPhase, ite_mul,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hc), zero_mul] using he
  have hh := capRotContinuous.tendsto _ |>.comp (hu.inv.prodMk_nhds hx)
  simpa only [Function.comp_def, X, Pi.inv_apply, Circle.coe_inv_eq_conj,
    rot_conj_inv (fun i => Circle.norm_coe (U i)), rot_conj_inv (fun i => Circle.norm_coe (u _ i))]
    using hh

/-- Signed canonical slopes and limiting data for arbitrary families of
global minimizers, after passing to a finer nontrivial filter. -/
theorem capProfile [l.NeBot] (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (hA : Tendsto A l atTop) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) = gap d k c (A n)) :
    ∃ (f : Filter ι) (e : Equiv.Perm (Fin k)) (u : ι → Fin d → Circle)
      (b x : ι → Fin k → ℝ), f ≤ l ∧ f.NeBot ∧
      Tendsto x f (𝓝 (optNodes k)) ∧ Tendsto b f (𝓝 (fun j => (nodeDen (optNodes k) j)⁻¹)) ∧
      Tendsto (fun n => gapPhase c (u n) (k-1)) f (𝓝 1) ∧
      (∀ S : Finset (Fin d), S.card < k → Tendsto
        (fun n => gapCoord c (u n) (weightedSum (w n) (v n)) S - gapPhase c (u n) S.card)
        f (𝓝 0)) ∧
      ∀ᶠ n in f, CapAligned c (A n) (gapScale k (A n)) (w n) (v n) e (u n) (b n) (x n) := by
  obtain ⟨f,e,u,b,x,U,β,y,hfl,hf,h,hs,hσ,hye,hbe,hy,hd,hm⟩ :=
    capOptimalLimit hk hkd hc hA hw he
  have he' := he.filter_mono hfl
  have hw' := hw.filter_mono hfl
  have hA' := hA.mono_left hfl
  have ha := hA'.eventually (eventually_gt_atTop (0:ℝ))
  have heq := capEqual hk hkd hc h hA' he' (node_injective hd) hσ hm hw'
  let t := gapScale k ∘ A
  let Y n := capMean (x n)
  have hY : Tendsto Y f (𝓝 y) := capMean_tendsto (by omega) h.nodes
  obtain ⟨a,hat,hax⟩ := capRecenter hk h.scale hY hy
  let σ := gapPhase c U (k-1)
  obtain ⟨q,ε,hq,hε⟩ := capOrient (by omega : 0 < d) hσ
  let z n i := q i * u n i * capRay (t n * a n)
  let Z i := q i * U i
  let R (n : ι) := Real.sqrt (1 + (t n * a n)^2)
  let D n j := 1 + t n^2*a n*Y n (e j)
  let X n j := (Y n (e j) - a n) / D n j
  let B n j := b n (e j) * σ * (D n j / R n)^d
  have hR : Tendsto R f (𝓝 1) := by simpa using! (((h.scale.mul hat).pow 2).const_add 1).sqrt
  have hD j : Tendsto (fun n => D n j) f (𝓝 1) := by
    simpa using! ((((h.scale.pow 2).mul hat).mul (hY.apply_nhds (e j))).const_add 1)
  have hz : Tendsto z f (𝓝 Z) := by
    have hr := ((capRay_continuous.tendsto _).comp (h.scale.mul hat))
    rw [zero_mul, capRay_zero] at hr
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa using! ((h.frames.apply_nhds i).const_mul (q i)).mul hr
  have hZ : gapPhase c Z (k-1) = 1 := capOrient_phase hσ hq hε U rfl
  refine ⟨f,e,z,B,X,hfl,hf,?_,?_,?_,?_,?_⟩
  · refine tendsto_pi_nhds.mpr fun j => ?_
    simpa [hye] using! ((hY.apply_nhds (e j)).sub hat).div (hD j) one_ne_zero
  · refine tendsto_pi_nhds.mpr fun j => ?_
    have hh := ((h.weights.apply_nhds (e j)).mul_const σ).mul (((hD j).div hR one_ne_zero).pow d)
    have hσ' : σ^2 = 1 := by rw [← sq_abs, show |σ| = 1 from hσ, one_pow]
    rw [hbe, mul_right_comm _ _ σ, ← show σ = gapPhase c U (k-1) from rfl, ← sq, hσ'] at hh
    simpa using! hh
  · rw [← hZ]
    exact ((gapPhase_cont c _).tendsto _).comp hz
  · intro S hS
    have ht := (gap_scaled_limits hk hkd hc).1.comp hA'
    have hb := (ht.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
    have hl := capCoordinates h hk hkd hc ((he'.and hb).mono fun n hn => by
      rw [hn.1]
      exact hn.2)
    have hT := capLimitTrunc hc h.frames hl
    have heZ (i) : (Z i : ℂ)^2 = (U i : ℂ)^2 := by
      have hεi := Circle.norm_coe (q i)
      rw [hq, Complex.norm_real, Real.norm_eq_abs] at hεi
      have hi : ε i ^ 2 = 1 := by rw [← sq_abs, hεi, one_pow]
      simp only [Z, Circle.coe_mul, hq, mul_pow, ← Complex.ofReal_pow, hi, Complex.ofReal_one,
        one_mul]
    rw [← trunc_sign heZ (fun i => Circle.norm_coe (U i)) c k] at hT
    have hh := ((capRotContinuous.tendsto _).comp (hz.prodMk_nhds hT)).apply_nhds (gapWord S)
    have hp := ((gapPhase_cont c S.card).tendsto _).comp hz
    simpa only [Function.comp_apply, gapCoord, rot_trunc (fun i => Circle.norm_coe (Z i)),
      gapWord_weight, ite_eq_left hS, rot_T, gapPhase, sub_self] using (hh.div_const ‖c‖).sub hp
  · filter_upwards [hs,ha,hw',heq,hax] with n hn han hwn hxn hcn
    refine capAligned_of_slopes hc han (gapScale_pow hk han) hwn ?_ ?_
    · unfold X D
      rw [Equiv.sum_comp e (fun j => (Y n j - a n) / (1 + t n^2*a n*Y n j))]
      exact hcn.2
    have hh j i := capOrient_rotation (hq i) (show across (u n i) (v n (e j) i) =
        along (u n i) (v n (e j) i) * (t n * Y n (e j)) by rw [hn.slope, hxn]; rfl)
      (hcn.1 (e j))
    refine ⟨fun j i => (hh j i).2,fun j => ?_⟩
    have hmul i : along (z n i) (v n (e j) i) =
        ε i * along (u n i) (v n (e j) i) * (D n j / R n) := (hh j i).1
    simp only [Function.comp_apply, B, hn.weight, hmul, prod_mul_distrib, hε, prod_const,
      card_univ, Fintype.card_fin, σ]
    ring

/-- For all sufficiently large caps, each minimizing decomposition has
a common slope list after slot rotations. -/
theorem capAligned_eventually (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∀ᶠ A in atTop, ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle) (b x : Fin k → ℝ),
        CapAligned c A (gapScale k A) w v e u b x := by
  by_contra h
  simp only [not_eventually, frequently_iff_neBot] at h
  let S := {A : ℝ | ¬ ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
    (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
    ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle) (b x : Fin k → ℝ),
      CapAligned c A (gapScale k A) w v e u b x}
  let l := atTop ⊓ 𝓟 S
  have hn : l.NeBot := h
  have ha : Tendsto id l atTop := tendsto_id.mono_left inf_le_left
  have hs : ∀ᶠ A in l, A ∈ S :=
    (eventually_principal.mpr fun _ h' => h').filter_mono inf_le_right
  have hp (A) (hA : A ∈ S) : ∃ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) ∧ gapError c k (weightedSum w v) = gap d k c A ∧
      ¬ ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle) (b x : Fin k → ℝ),
        CapAligned c A (gapScale k A) w v e u b x := by
    simp only [S, Set.mem_ofPred_eq, not_forall, exists_prop] at hA
    exact hA
  choose! w v hw he hno using hp
  obtain ⟨f,e,u,b,x,hf,_,_,_,_,_,hx⟩ := capProfile (w := w) (v := v)
    hk hkd hc ha (hs.mono hw) (hs.mono he)
  obtain ⟨A,hA,hx'⟩ := ((hs.filter_mono hf).and hx).exists
  exact hno A hA ⟨e,u A,b A,x A,hx'⟩

/-- The two minima agree exactly on a terminal interval of finite caps. -/
theorem gap_eq_symGap (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∀ᶠ A in atTop, gap d k c A = symGap d k c A := by
  filter_upwards [eventually_gt_atTop 0, capAligned_eventually hk hkd hc] with A hA hall
  obtain ⟨w,v,hw,he⟩ := gap_attained d k c hA.le
  obtain ⟨e,u,b,x,h⟩ := hall w v hw he
  have ht := gapScale_pos k hA
  refine le_antisymm (gap_le_symGap d k c hA.le) ?_
  rw [← he, gapError, gapCoord_square c u]
  refine (capComparison (by omega) hc hA ht (gapScale_pow hk hA) u h.cap).trans_eq ?_
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [← h.coord, mul_div_cancel_left₀ _ (pow_ne_zero _ ht.ne')]

end FlatteningBorderRank.RealExample
end
end
