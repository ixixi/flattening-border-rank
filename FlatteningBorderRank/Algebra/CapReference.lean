module

public import FlatteningBorderRank.Algebra.CapAction
public import FlatteningBorderRank.Algebra.CapGlobal

/-! # A common symmetric representative and its signed factors -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {A t : ℝ} {w : Fin k → ℝ} {v : Fin k → Fin d → Circle}
    {e : Equiv.Perm (Fin k)} {u : Fin d → Circle} {b x : Fin k → ℝ}

def capSigned (d : ℕ) (c : ℂ) (A t : ℝ) (b x : Fin k → ℝ) (j : Fin k) : ℝ :=
  A * ‖c‖ * b j * Real.sqrt (1 + (t * x j)^2) ^ d

def capReference (d : ℕ) (c : ℂ) (A t : ℝ) (b x : Fin k → ℝ) (z : Circle) :
    Arr ℝ (format d) :=
  weightedSum (capSigned d c A t b x) (fun j _ => z * capRay (t*x j))

theorem capSigned_abs (hA : 0 < A) (h : CapAligned c A t w v e u b x) (j : Fin k) :
    |capSigned d c A t b x j| = |w (e j)| := by
  rw [h.ratio]
  simp only [capSigned, abs_mul, abs_of_pos hA, abs_of_nonneg (norm_nonneg _), abs_pow,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]

/-- The signs multiply into the signed coefficient of a product. -/
theorem CapAligned.signs (h : CapAligned c A t w v e u b x) (hc : c ≠ 0) (hA : 0 < A) :
    ∃ ε : Fin k → Fin d → ℝ, (∀ j i, |ε j i| = 1) ∧
      (∀ j i, (v (e j) i : ℂ) = (ε j i : ℂ) * ↑(u i * capRay (t*x j))) ∧
      ∀ j, w (e j) * ∏ i, ε j i = capSigned d c A t b x j := by
  let R (j) := Real.sqrt (1 + (t*x j)^2)
  let ε j i := along (u i) (v (e j) i) * R j
  have hh : CapSlopes c A t (w ∘ e) (v ∘ e) u b (fun j _ => x j) := ⟨h.slope,h.weight⟩
  have hr j : 0 < R j := by unfold R; positivity
  refine ⟨ε,fun j i => ?_,fun j i => ?_,fun j => ?_⟩
  · rw [show ε j i = _ from rfl, abs_mul, abs_of_pos (hr _)]
    exact hh.length _ _
  · have he := h.slope j i
    have h1 := dir_unit (u i)
    simp [along,across,dir] at he h1
    apply Complex.ext
    all_goals
      simp [ε,along,dir,capRay_coe,R,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,
        Complex.div_ofReal_im]
      have hn : 0 < Real.sqrt (1+(t*x j)^2) := hr j
      field_simp
    · linear_combination - (v (e j) i : ℂ).re * h1 - (u i : ℂ).im * he
    · linear_combination - (v (e j) i : ℂ).im * h1 + (u i : ℂ).re * he
  · simp only [ε, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, capSigned,
      h.weight, R]
    have hn := norm_ne_zero_iff.mpr hc
    field_simp

theorem CapAligned.reference (h : CapAligned c A t w v e u b x) (hc : c ≠ 0) (hA : 0 < A)
    (z : Circle) :
    weightedSum w v = capRotate (fun i => u i / z) (capReference d c A t b x z) := by
  obtain ⟨ε,_,hv,hw⟩ := h.signs hc hA
  rw [capReference, capRotate_weighted]
  funext a
  simp only [weightedSum]
  rw [← Equiv.sum_comp e (fun j => w j * ∏ i, dir (v j i) (a i))]
  refine sum_congr rfl fun j _ => ?_
  have hi i : dir (v (e j) i) (a i) = ε j i * dir (u i * capRay (t*x j)) (a i) := by
    simp [dir,hv,Complex.mul_re,Complex.mul_im,mul_ite]
  simp only [hi, prod_mul_distrib, ← mul_assoc, hw, div_mul_cancel]

theorem capPhase_unit (hc : c ≠ 0) (h : gapPhase c u (k-1) = 1) :
    c * (∏ i, (u i : ℂ)) * Complex.I^(k-1) = ↑‖c‖ := by
  let a := c * (∏ i, (u i : ℂ)) * Complex.I^(k-1)
  have ha : a.re = ‖c‖ := (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hc)).mp h
  have hn : ‖a‖ = ‖c‖ := by simp [a,norm_prod]
  have hs := Complex.normSq_eq_norm_sq a
  rw [Complex.normSq_apply,ha,hn] at hs
  exact Complex.ext ha (by rw [Complex.ofReal_im]; nlinarith only [hs])

theorem capPhase_prod (hc : c ≠ 0) (h : gapPhase c u (k-1) = 1) {z : Circle}
    (hz : gapPhase c (fun _ : Fin d => z) (k-1) = 1) : ∏ i, u i / z = 1 := by
  have he := (capPhase_unit hc h).trans (capPhase_unit hc hz).symm
  have hp := mul_left_cancel₀ hc (mul_right_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) he)
  rw [prod_div_distrib, div_eq_one]
  apply Circle.ext
  exact (map_prod Circle.coeHom u univ).trans
    (hp.trans (map_prod Circle.coeHom (fun _ : Fin d => z) univ).symm)

/-- A signed symmetric decomposition in a fixed frame. -/
def CapBranch.reference (B : CapBranch d k) (c : ℂ) (A : ℝ) (z : Circle) :
    Arr ℝ (format d) :=
  let t := gapScale k A
  let X := B.X (t^2)
  capReference d c A t (capWeight k t X) X.1 z

/-- Every minimizing decomposition is obtained from the same signed
powers by a permutation, independent factor signs and rotations of total
phase one. -/
theorem CapBranch.decompositions (B : CapBranch d k) (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    {z : Circle} (hz : gapPhase c (fun _ : Fin d => z) (k-1) = 1) :
    ∀ᶠ A in atTop,
      let t := gapScale k A
      let X := B.X (t^2)
      let b := capWeight k t X
      ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      ∃ (e : Equiv.Perm (Fin k)) (q : Fin d → Circle) (ε : Fin k → Fin d → ℝ),
        (∏ i, q i) = 1 ∧ (∀ j i, |ε j i| = 1) ∧
        (∀ j i, (v (e j) i : ℂ) = (ε j i : ℂ) * ↑(q i * (z * capRay (t*X.1 j)))) ∧
        (∀ j, w (e j) * ∏ i, ε j i = capSigned d c A t b X.1 j) ∧
        weightedSum w v = capRotate q (B.reference c A z) := by
  filter_upwards [eventually_gt_atTop 0, B.aligned hk hkd hc] with A hA h
  intro t X b w v hw he
  obtain ⟨e,u,hu,ha⟩ := h w v hw he
  obtain ⟨ε,hε,hv,hw'⟩ := ha.signs hc hA
  refine ⟨e,fun i => u i/z,ε,capPhase_prod hc hu hz,hε,?_,hw',ha.reference hc hA z⟩
  intro j i
  rw [← mul_assoc, div_mul_cancel]
  exact hv j i

/-- The reference is feasible and optimal, and its orbit comprises
exactly the optimal tensors. -/
theorem CapBranch.orbit (B : CapBranch d k) (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    {z : Circle} (hz : gapPhase c (fun _ : Fin d => z) (k-1) = 1) :
    ∀ᶠ A in atTop,
      CapMinimum c k A (B.reference c A z) ∧ Symmetric (B.reference c A z) ∧
      ∀ Y, CapMinimum c k A Y ↔
        ∃ q : Fin d → Circle, (∏ i, q i) = 1 ∧ Y = capRotate q (B.reference c A z) := by
  filter_upwards [eventually_gt_atTop 0, B.decompositions hk hkd hc hz] with A hA h
  have hrep : CapMinimum c k A (B.reference c A z) := by
    obtain ⟨w,v,hw,he⟩ := gap_attained d k c hA.le
    obtain ⟨_,q,_,hq,_,_,_,hY⟩ := h w v hw he
    have hm : CapMinimum c k A (weightedSum w v) := ⟨⟨w,v,hw,rfl⟩,he⟩
    have hi : (∏ i, (q⁻¹) i) = 1 := by simp [prod_inv_distrib,hq]
    have hr := hm.rotate q⁻¹ hi
    rwa [hY,← capRotate_mul,inv_mul_cancel,capRotate_one] at hr
  refine ⟨hrep,symmWeighted _ _, fun Y => ⟨?_,?_⟩⟩
  · rintro ⟨⟨w,v,hw,rfl⟩,he⟩
    obtain ⟨_,q,_,hq,_,_,_,hY⟩ := h w v hw he
    exact ⟨q,hq,hY⟩
  · rintro ⟨q,hq,rfl⟩
    exact hrep.rotate q hq

theorem CapAligned.reference_coord (h : CapAligned c A t w v e u b x) (hc : c ≠ 0)
    (hA : 0 < A) (z : Circle) (S : Finset (Fin d)) :
    t^(k-1) * gapCoord c (fun _ => z) (capReference d c A t b x z) S =
      t^S.card * ∑ j, b j * x j ^ S.card := by
  have he (p : Fin d → Circle) (Y : Arr ℝ (format d)) :
      rot (fun i => p i) Y = capRotate p⁻¹ Y := by
    simp only [capRotate, Pi.inv_apply, inv_inv]
  have hh : u⁻¹ * (fun i => u i / z) = (fun _ : Fin d => z)⁻¹ := by
    funext i
    simp [div_eq_mul_inv]
  rw [← h.coord, h.reference hc hA z, gapCoord, gapCoord, he, he, ← capRotate_mul, hh]

/-- In the chosen common frame the representative tends to the symmetric
nearest truncation from the unbounded problem. -/
theorem CapBranch.reference_limit (B : CapBranch d k) (hk : 2 ≤ k) (hkd : k < d)
    (hc : c ≠ 0) {z : Circle} (hz : gapPhase c (fun _ : Fin d => z) (k-1) = 1) :
    Tendsto (fun A => B.reference c A z) atTop
      (𝓝 (trunc (fun _ => (z : ℂ)) c k)) := by
  let Z := fun _ : Fin d => z
  have hp : gapPhase c Z k = 0 := by
    have he := gapPhase_pair hc Z (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), show gapPhase c Z (k-1) = 1 from hz] at he
    nlinarith
  have hφ := capPhase_eq hk (p := 0) (by simpa using (show gapPhase c Z (k-1) = 1 from hz)) hp
  have ht := gapScale_tendsto hk
  have hs : Tendsto (fun A => (gapScale k A)^2) atTop (𝓝 0) := by simpa using ht.pow 2
  have hx := ht.prodMk_nhds (B.analytic.continuousAt.tendsto.comp hs)
  rw [B.base] at hx
  let X₀ : CapVars k := (optNodes k,0)
  have hp₀ : |X₀.2.2| < 1 := by simp [X₀]
  apply capLimitTrunc (u := fun _ => Z) hc tendsto_const_nhds
  intro S
  split
  next hm =>
    have he := (capLow_analytic 0 hp₀ S.card).continuousAt.tendsto.comp hx
    have he' : capLow k X₀ S.card = gapPhase c Z S.card := by simp [X₀, capLow, hφ]
    rw [he'] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop 0, B.aligned hk hkd hc,
      ht.eventually (B.injective hk), ht.eventually B.centered] with A hA ha hi hc'
    obtain ⟨w,v,hw,he⟩ := gap_attained d k c hA.le
    obtain ⟨e,u,_,h⟩ := ha w v hw he
    apply mul_left_cancel₀ (pow_ne_zero (k-1) (gapScale_pos k hA).ne')
    simp only [Function.comp_apply, Z, CapBranch.reference, h.reference_coord hc hA]
    rw [capWeight, capCenter_eq hc', capMoments hi _ hm]
    rw [mul_left_comm (gapScale k A ^ S.card), ← pow_add, Nat.add_sub_of_le
      (by omega : S.card ≤ k-1), mul_comm]
  next hm =>
    have hi₀ : Function.Injective X₀.1 := node_injective (optNodes_den hk)
    have he := (ht.pow 2).mul ((capHigh_analytic 0 hi₀ hp₀ S.card).continuousAt.tendsto.comp hx)
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop 0, B.aligned hk hkd hc, ht.eventually (B.injective hk),
      ht.eventually B.centered] with A hA ha hi hc'
    obtain ⟨w,v,hw,he⟩ := gap_attained d k c hA.le
    obtain ⟨e,u,_,h⟩ := ha w v hw he
    apply mul_left_cancel₀ (pow_ne_zero (k-1) (gapScale_pos k hA).ne')
    have hh := capHigh_factor hk (gapScale k A) hi (le_of_not_gt hm)
    rw [capCenter_eq hc'] at hh
    simp only [Function.comp_apply, Z, CapBranch.reference, h.reference_coord hc hA]
    rw [← hh, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k-1 ≤ S.card)]

end FlatteningBorderRank.RealExample
end
end
