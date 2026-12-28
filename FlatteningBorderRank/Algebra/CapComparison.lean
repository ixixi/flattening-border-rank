module

public import FlatteningBorderRank.Algebra.CapRepair

/-! # Exact equality of slot coordinates for minimizing families -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {ι : Type*} {l : Filter ι} {A t : ι → ℝ}
  {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}
  {u : ι → Fin d → Circle} {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ}
  {U : Fin d → Circle} {β y : Fin k → ℝ}
variable {F : ι → Finset (Fin d) → ℝ} {a : ℕ → ℝ} {s : ι → ℝ}

/-- Multiplication by t improves the order of a congruence. -/
theorem GapCongr.timesScale {f g : ι → ℝ} (h : GapCongr l s f g)
    (ht : Tendsto t l (𝓝 0)) :
    GapCongr l (fun n => t n * s n) (fun n => t n * f n) (fun n => t n * g n) := by
  obtain ⟨a,ha,hb⟩ := h.limit
  refine ⟨⟨_,ht.mul ha,ht.mul hb⟩, ((Asymptotics.isBigO_refl t l).mul h.error).congr' ?_ .rfl⟩
  exact Eventually.of_forall fun _ => mul_sub _ _ _

theorem capCoordinates (h : GapConvergence l c A t w v u b x U β (fun j _ => y j))
    (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) {B : ℝ}
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) / t n ^ 2 ≤ B)
    (S : Finset (Fin d)) :
    Tendsto (fun n => gapCoord c (u n) (weightedSum (w n) (v n)) S) l
      (𝓝 (if S.card < k then gapPhase c U S.card else 0)) := by
  split
  next hs =>
    have hh := h.discrepancies hk hkd hc he
    have hl : Tendsto (fun n =>
        (gapCoord c (u n) (weightedSum (w n) (v n)) S - gapPhase c (u n) S.card) ^ 2) l
        (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hh
      refine Eventually.of_forall fun n => le_add_of_le_of_nonneg ?_ (by positivity)
      exact single_le_sum (s := univ.filter (fun S : Finset (Fin d) => S.card < k)) (a := S)
        (f := fun T => (gapCoord c (u n) (weightedSum (w n) (v n)) T - gapPhase c (u n) T.card)^2)
        (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨mem_univ _, hs⟩)
    have h0 := tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hl.sqrt :
        Tendsto (fun n => ‖gapCoord c (u n) (weightedSum (w n) (v n)) S -
          gapPhase c (u n) S.card‖) l (𝓝 0))
    simpa using h0.add (((gapPhase_cont c S.card).tendsto _).comp h.frames)
  next hs =>
    have hh := (h.scale.pow (S.card-(k-1))).mul
      (((mixedMoment_cont S).tendsto _).comp (h.weights.prodMk_nhds h.nodes))
    rw [zero_pow (by omega), zero_mul] at hh
    apply hh.congr'
    filter_upwards [h.charts,h.pos] with n hn hp
    exact (hn.upper_coord hp (le_of_not_gt hs)).symm

theorem capLowCongr [l.NeBot] (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < t n)
    (hc : ∀ᶠ n in l, ∀ S, t n^(k-1) * F n S = t n^S.card * mixedMoment (b n) (x n) S)
    (hl : ∀ S, Tendsto (fun n => F n S) l (𝓝 (a S.card)))
    (S T : Finset (Fin d)) (hs : S.card < k) (hst : S.card = T.card) :
    GapCongr l (fun n => capSpread (F n)) (fun n => mixedMoment (b n) (x n) S)
      (fun n => mixedMoment (b n) (x n) T) := by
  have he (Q : Finset (Fin d)) (hq : S.card = Q.card) :
      (fun n => t n ^ (k-1-S.card) * F n Q) =ᶠ[l] (fun n => mixedMoment (b n) (x n) Q) := by
    filter_upwards [hc, hp] with n hn hpn
    apply mul_left_cancel₀ (pow_ne_zero Q.card hpn.ne')
    rw [← hn, ← mul_assoc, ← pow_add, ← hq, Nat.add_sub_of_le (by omega)]
  exact ((GapCongr.refl (ht.pow _)).mul (capSpread_congr hl hst)).congr (he S rfl) (he T hst)

/-- At low weight the two coordinates agree exactly. At every higher
weight a positive power of t improves the quadratic error. -/
theorem capScoreCongr (hk : 2 ≤ k) (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < t n)
    (hc : ∀ᶠ n in l, ∀ S, t n^(k-1) * F n S = t n^S.card * mixedMoment (b n) (x n) S)
    (hl : ∀ S, Tendsto (fun n => F n S) l (𝓝 (a S.card)))
    {B Z : ι → Fin k → ℝ}
    (he : ∀ m < k, ∀ᶠ n in l, (∑ j, B n j * Z n j ^ m) =
      capAverage (mixedMoment (b n) (x n)) m)
    (hh : ∀ m ≤ d, GapCongr l (fun n => s n ^ 2) (fun n => ∑ j, B n j * Z n j ^ m)
      (fun n => capAverage (mixedMoment (b n) (x n)) m))
    (S : Finset (Fin d)) :
    GapCongr l (fun n => t n * s n ^ 2)
      (fun n => t n^S.card * (∑ j, B n j * Z n j ^ S.card) / t n^(k-1))
      (fun n => capAverage (F n) S.card) := by
  have hav : ∀ᶠ n in l, t n^(k-1) * capAverage (F n) S.card =
      t n^S.card * capAverage (mixedMoment (b n) (x n)) S.card := by
    filter_upwards [hc] with n hn
    rw [← capAverage_smul (F := fun Q => t n^(k-1) * F n Q) _ (fun _ _ => rfl)]
    refine capAverage_smul _ (fun Q hQ => ?_)
    rw [hn, capLayer_mem.mp hQ]
  by_cases hs : S.card < k
  · have ha := capAverage_tendsto (F := F) (a := a S.card) (capLayer_le S)
      (fun T hT => hT ▸ hl T)
    refine (GapCongr.refl ha).congr ?_ .rfl
    filter_upwards [hp, hav, he _ hs] with n hn ha' he'

    rw [eq_div_iff (pow_ne_zero _ hn.ne'), mul_comm, he', ha']
  · refine (((GapCongr.refl (ht.pow (S.card-k))).mul (hh S.card (capLayer_le S))).timesScale ht).congr
      ?_ ?_
    · filter_upwards [hp] with n hn

      rw [eq_div_iff (pow_ne_zero _ hn.ne'), ← mul_assoc, mul_right_comm, ← pow_succ',
        ← pow_add, show S.card-k+1+(k-1) = S.card by omega]
    · filter_upwards [hp, hav] with n hn ha'

      apply mul_left_cancel₀ (pow_ne_zero (k-1) hn.ne')
      rw [ha', ← mul_assoc (t n), ← pow_succ', ← mul_assoc, ← pow_add,
        show k-1+(S.card-k+1) = S.card by omega]

/-- The total possible increase in the error of the layer means is
O(t) times the saving in within-layer squared deviations. -/
theorem capSavings [l.NeBot] (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (h : GapConvergence l c A t w v u b x U β (fun j _ => y j))
    (hA : ∀ᶠ n in l, 0 < A n) (htA : ∀ᶠ n in l, t n^(k-1) = (A n)⁻¹)
    (hl : ∀ S, Tendsto (fun n => gapCoord c (u n) (weightedSum (w n) (v n)) S)
      l (𝓝 (a S.card)))
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) = gap d k c (A n))
    (hi : Function.Injective y)
    (hm : Matches β (fun j (_ : Fin d) => y j) (gapPhase c U (k-1)))
    (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (hs : s = fun n => capSpread (gapCoord c (u n) (weightedSum (w n) (v n))))
    (hx : ∀ j i, GapCongr l s (fun n => x n j i) (fun n => capMean (x n) j)) :
    ∀ᶠ n in l, s n = 0 := by
  let F n := gapCoord c (u n) (weightedSum (w n) (v n))
  have ha : ∀ᶠ n in l, ∀ j, b n j ^ 2 * (∏ i, (1 + (t n*x n j i)^2)) ≤ 1 := by
    filter_upwards [hw, hA, h.charts] with n hn hAn hch j
    have hw' : |w n j| / (A n * ‖c‖) ≤ 1 :=
      (div_le_one (mul_pos hAn (norm_pos_iff.mpr hc))).mpr (hn j)
    have hle := pow_le_pow_left₀ (by positivity) hw' 2
    rw [hch.2.2 j, mul_pow, sq_abs, ← prod_pow, one_pow] at hle
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ 1 + (t n*x n j _ )^2)] using hle
  have ht : Tendsto s l (𝓝 0) := hs.symm ▸ capSpread_tendsto hl
  obtain ⟨B,Z,hh,hlo,hhi⟩ := capRepair hk hkd h.scale ht h.nodes hi hx h.weights ha hm
  let C n (S : Finset (Fin d)) := t n^S.card * (∑ j, B n j * Z n j ^ S.card) / t n^(k-1)
  have hC (S : Finset (Fin d)) := capScoreCongr (F := F) hk h.scale h.pos
    (h.charts.mono fun _ hn => hn.1) hl hlo hhi S
  have hh' := GapCongr.sum univ fun S _ =>
    ((hC S).sub (GapCongr.refl (((gapPhase_cont c S.card).tendsto _).comp h.frames))).powers 2
  obtain ⟨D,_,hb⟩ := hh'.bound (h.pos.mono fun _ hn => mul_nonneg hn.le (sq_nonneg _))
  have hd : ∀ᶠ n in l, D*t n < 1 :=
    (h.scale.const_mul D).eventually_lt_const (by simp)
  filter_upwards [hh,hA,h.pos,htA,he,hb,hd] with n hn han htn htAn hen hbn hdn
  have hle := hen.le.trans ((gap_le_symGap d k c han.le).trans
    (capComparison (by omega) hc han htn htAn (u n) hn))
  rw [gapError, gapCoord_square c (u n), capSpread_decomposition, sub_le_sub_iff_right] at hle
  have hss : s n = capSpread (F n) := congrFun hs n
  rw [← show s n = capSpread (gapCoord c (u n) (weightedSum (w n) (v n))) from hss] at hle
  have hi' : s n ^ 2 ≤ D * (t n * s n ^ 2) :=
    (le_sub_iff_add_le.mpr hle).trans (abs_le.mp hbn).2
  by_contra hn'
  linarith only [hi', mul_lt_mul_of_pos_right hdn (sq_pos_of_ne_zero hn')]

theorem capEqual [l.NeBot] (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    (h : GapConvergence l c A (gapScale k ∘ A) w v u b x U β (fun j _ => y j))
    (hA : Tendsto A l atTop)
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) = gap d k c (A n))
    (hi : Function.Injective y) (hσ : |gapPhase c U (k-1)| = 1)
    (hm : Matches β (fun j (_ : Fin d) => y j) (gapPhase c U (k-1)))
    (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖) :
    ∀ᶠ n in l, ∀ j i, x n j i = capMean (x n) j := by
  let F n := gapCoord c (u n) (weightedSum (w n) (v n))
  let s n := capSpread (F n)
  have ha := hA.eventually (eventually_gt_atTop (0 : ℝ))
  have ht := (gap_scaled_limits hk hkd hc).1.comp hA
  have hb := (ht.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have hl := capCoordinates h hk hkd hc ((he.and hb).mono fun n hn => by
    rw [hn.1]
    exact hn.2)
  let a (m : ℕ) := if m < k then gapPhase c U m else 0
  have hlow := capLowCongr (F := F) (a := a) h.scale h.pos (h.charts.mono fun _ hn => hn.1) hl
  have hslot := capSlotCongr h hkd.le hm (abs_ne_zero.mp (hσ.trans_ne one_ne_zero)) hlow
  have hx := capMean_congr (by omega : 0 < d) hslot
  have hz : ∀ᶠ n in l, s n = 0 := capSavings (a := a) hk hkd hc h ha
    (ha.mono fun _ hn => gapScale_pow hk hn) hl he hi hm hw rfl hx
  refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
  obtain ⟨C,_,hC⟩ := (hx j i).bound (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  filter_upwards [hz,hC] with n hn hcn
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (hcn.trans_eq (by change C*s n = 0; rw [hn, mul_zero])))

end FlatteningBorderRank.RealExample
end
end
