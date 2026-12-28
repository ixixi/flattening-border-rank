module

public import FlatteningBorderRank.Algebra.CapGlobal
public import FlatteningBorderRank.Algebra.CapAction

/-! # Transport between nonzero complex amplitudes

A common rotation and a positive rescaling preserve normalized error and
the ratio of each absolute weight to its cap.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology SimApprox

variable {d k : ℕ} {c z : ℂ} {A t : ℝ} {r : Circle}

theorem capChange_exists (hd : 0 < d) (hc : c ≠ 0) (hz : z ≠ 0) :
    ∃ r : Circle, z * (r : ℂ)^d * (‖c‖ : ℂ) = c * (‖z‖ : ℂ) := by
  have hc' := norm_pos_iff.mpr hc
  have hz' := norm_pos_iff.mpr hz
  let p := c * (‖z‖ : ℂ) / (z * (‖c‖ : ℂ))
  have hp : ‖p‖ = 1 := by
    simp only [p, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [mul_comm ‖z‖, div_self (by positivity)]
  obtain ⟨r,h⟩ := circle_pow_surjective hd (⟨p,mem_sphere_zero_iff_norm.mpr hp⟩ : Circle)
  have hr : (r : ℂ)^d = p := by rw [← Circle.coe_pow, show r^d = _ from h]
  refine ⟨r,?_⟩
  rw [hr, mul_comm z, mul_assoc, show p = _ from rfl]
  exact div_mul_cancel₀ _ (mul_ne_zero hz (Complex.ofReal_ne_zero.mpr hc'.ne'))

theorem capChange_inv (hr : z * (r : ℂ)^d * (‖c‖ : ℂ) = c * (‖z‖ : ℂ)) :
    c * (↑(r⁻¹) : ℂ)^d * (‖z‖ : ℂ) = z * (‖c‖ : ℂ) := by
  rw [Circle.coe_inv, inv_pow, mul_right_comm, ← hr]
  field_simp [r.coe_ne_zero]

theorem capChange_phase (hc : c ≠ 0) (hz : z ≠ 0)
    (hr : z * (r : ℂ)^d * (‖c‖ : ℂ) = c * (‖z‖ : ℂ))
    (u : Fin d → Circle) (m : ℕ) :
    gapPhase z (fun i => r*u i) m = gapPhase c u m := by
  simp only [gapPhase, Circle.coe_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [div_eq_div_iff (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hc),
    ← Complex.re_mul_ofReal, ← Complex.re_mul_ofReal]
  congr 1
  linear_combination (∏ i, (u i : ℂ)) * Complex.I^m * hr

theorem capChange_pair (r u v : Circle) :
    along (r*u) (r*v) = along u v ∧ across (r*u) (r*v) = across u v := by
  have h := dir_unit r
  simp [along,across,dir,Complex.mul_re,Complex.mul_im] at *
  constructor
  · linear_combination ((u:ℂ).re*(v:ℂ).re + (u:ℂ).im*(v:ℂ).im) * h
  · linear_combination ((u:ℂ).re*(v:ℂ).im - (u:ℂ).im*(v:ℂ).re) * h

theorem capChange_coord (hc : c ≠ 0) (hz : z ≠ 0) (r : Circle)
    (w : Fin k → ℝ) (v : Fin k → Fin d → Circle) (u : Fin d → Circle) (S : Finset (Fin d)) :
    gapCoord z (fun i => r*u i)
        (weightedSum (fun j => (‖z‖/‖c‖) * w j) (fun j i => r * v j i)) S =
      gapCoord c u (weightedSum w v) S := by
  rw [gapCoord_weighted, gapCoord_weighted]
  simp only [(capChange_pair r _ _).1, (capChange_pair r _ _).2, mul_assoc, ← mul_sum]
  field_simp [norm_ne_zero_iff.mpr hc,norm_ne_zero_iff.mpr hz]

theorem capChange_error (hc : c ≠ 0) (hz : z ≠ 0)
    (hr : z * (r : ℂ)^d * (‖c‖ : ℂ) = c * (‖z‖ : ℂ))
    (w : Fin k → ℝ) (v : Fin k → Fin d → Circle) :
    gapError z k (weightedSum (fun j => (‖z‖/‖c‖) * w j) (fun j i => r * v j i)) =
      gapError c k (weightedSum w v) := by
  let u : Fin d → Circle := 1
  rw [gapError, gapError, gapCoord_square z (fun i => r*u i), gapCoord_square c u]
  simp only [capChange_phase hc hz hr, capChange_coord hc hz]

theorem capChange_bound (hc : c ≠ 0) (z : ℂ) {w : Fin k → ℝ}
    (hw : ∀ j, |w j| ≤ A * ‖c‖) (j : Fin k) :
    |(‖z‖/‖c‖) * w j| ≤ A * ‖z‖ := by
  have h : 0 ≤ ‖z‖/‖c‖ := by positivity
  rw [abs_mul, abs_of_nonneg h]
  exact (mul_le_mul_of_nonneg_left (hw j) h).trans_eq (by field_simp [norm_ne_zero_iff.mpr hc])

theorem capChange_le (hd : 0 < d) (hc : c ≠ 0) (hz : z ≠ 0) (hA : 0 ≤ A) (k : ℕ) :
    gap d k z A ≤ gap d k c A ∧ symGap d k z A ≤ symGap d k c A := by
  obtain ⟨r,hr⟩ := capChange_exists hd hc hz
  constructor
  · obtain ⟨w,v,hw,he⟩ := gap_attained d k c hA
    exact (gap_min d k z hA).2 ⟨_,_,capChange_bound hc z hw,(capChange_error hc hz hr w v).trans he⟩
  · obtain ⟨w,v,hw,he⟩ := (symGap_min d k c hA).1
    exact (symGap_min d k z hA).2 ⟨_,fun j => r*v j,capChange_bound hc z hw,
      (capChange_error hc hz hr w (fun j _ => v j)).trans he⟩

theorem gap_amplitude (hd : 0 < d) (hc : c ≠ 0) (hz : z ≠ 0) (hA : 0 ≤ A) (k : ℕ) :
    gap d k z A = gap d k c A ∧ symGap d k z A = symGap d k c A := by
  obtain ⟨h₁,h₂⟩ := capChange_le hd hc hz hA k
  obtain ⟨h₃,h₄⟩ := capChange_le hd hz hc hA k
  exact ⟨le_antisymm h₁ h₃,le_antisymm h₂ h₄⟩

theorem CapMinimum.change {Y : Arr ℝ (format d)} (h : CapMinimum c k A Y)
    (hd : 0 < d) (hc : c ≠ 0) (hz : z ≠ 0) (hA : 0 ≤ A)
    (hr : z * (r : ℂ)^d * (‖c‖ : ℂ) = c * (‖z‖ : ℂ)) :
    CapMinimum z k A ((‖z‖/‖c‖) • capRotate (fun _ => r) Y) := by
  obtain ⟨⟨w,v,hw,rfl⟩,he⟩ := h
  have hu : (‖z‖/‖c‖) • capRotate (fun _ => r) (weightedSum w v) =
      weightedSum (fun j => (‖z‖/‖c‖) * w j) (fun j i => r * v j i) := by
    rw [capRotate_weighted]
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, weightedSum, mul_sum, mul_assoc]
  rw [hu]
  exact ⟨⟨_,_,capChange_bound hc z hw,rfl⟩,(capChange_error hc hz hr w v).trans
    (he.trans (gap_amplitude hd hc hz hA k).1.symm)⟩

theorem CapAligned.change {w b y : Fin k → ℝ} {v : Fin k → Fin d → Circle}
    {e : Equiv.Perm (Fin k)} {u : Fin d → Circle} (h : CapAligned c A t w v e u b y)
    (hc : c ≠ 0) (hz : z ≠ 0) (r : Circle) :
    CapAligned z A t (fun j => (‖z‖/‖c‖) * w j) (fun j i => r*v j i) e
      (fun i => r*u i) b y := by
  refine ⟨h.center,fun j i => ?_,fun j => ?_,fun j => ?_,h.cap,fun S => ?_⟩
  · rw [(capChange_pair r _ _).1, (capChange_pair r _ _).2]
    exact h.slope j i
  · simp only [(capChange_pair r _ _).1]
    rw [h.weight j]
    field_simp [norm_ne_zero_iff.mpr hc,norm_ne_zero_iff.mpr hz]
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z‖/‖c‖), h.ratio]
    field_simp [norm_ne_zero_iff.mpr hc]
  · rw [capChange_coord hc hz]
    exact h.coord S

namespace CapBranch
variable (B : CapBranch d k)

theorem aligned_uniform (hk : 2 ≤ k) (hkd : k < d) :
    ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 →
    ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle), gapPhase c u (k-1) = 1 ∧
        CapAligned c A (gapScale k A) w v e u
          (capWeight k (gapScale k A) (B.X ((gapScale k A)^2))) (B.X ((gapScale k A)^2)).1 := by
  have ho : (1:ℂ) ≠ 0 := one_ne_zero
  have hd : 0 < d := by omega
  filter_upwards [eventually_gt_atTop 0,B.aligned hk hkd ho] with A hA h
  intro c hc w v hw he
  obtain ⟨r,hr⟩ := capChange_exists hd hc ho
  have he' := (capChange_error hc ho hr w v).trans
    (he.trans (gap_amplitude hd hc ho hA.le k).1.symm)
  obtain ⟨e,u,hp,hal⟩ := h _ _ (capChange_bound hc 1 hw) he'
  refine ⟨e,fun i => r⁻¹*u i,(capChange_phase ho hc (capChange_inv hr) u _).trans hp,?_⟩
  have ha := hal.change ho hc r⁻¹
  have hw' (j) : (‖c‖/‖(1:ℂ)‖) * ((‖(1:ℂ)‖/‖c‖) * w j) = w j := by
    field_simp [norm_ne_zero_iff.mpr hc]
  simpa only [hw', inv_mul_cancel_left] using ha

theorem saturation_uniform (hk : 2 ≤ k) (hkd : k < d) :
    ∀ᶠ A in atTop, StrictAnti (B.X ((gapScale k A)^2)).1 ∧
    ∀ c : ℂ, c ≠ 0 → ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle), gapPhase c u (k-1) = 1 ∧
        CapAligned c A (gapScale k A) w v e u
          (capWeight k (gapScale k A) (B.X ((gapScale k A)^2))) (B.X ((gapScale k A)^2)).1 ∧
        ∀ j, |w (e j)| = A * ‖c‖ ↔ capActive j := by
  have ht := gapScale_tendsto hk
  have hs : Tendsto (fun A => (gapScale k A)^2) atTop (𝓝 0) := by simpa using ht.pow 2
  filter_upwards [eventually_gt_atTop 0,B.aligned_uniform hk hkd,hs.eventually (B.ordered hk),
    ht.eventually B.active,ht.eventually B.centered] with A hA h ho ha hz
  refine ⟨ho,fun c hc w v hw he => ?_⟩
  obtain ⟨e,u,hp,hal⟩ := h c hc w v hw he
  refine ⟨e,u,hp,hal,fun j => ?_⟩
  rw [capHit_iff hc hA hal, ← ha j, capG, capCenter_eq hz]
  constructor <;> intro h' <;> linarith

theorem minimum_uniform (hk : 2 ≤ k) (hkd : k < d) :
    ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 →
      gap d k c A = B.F ((gapScale k A)^2) ∧ symGap d k c A = B.F ((gapScale k A)^2) := by
  filter_upwards [eventually_gt_atTop 0,B.minimum_value hk hkd one_ne_zero] with A hA he
  intro c hc
  have h := gap_amplitude (by omega : 0 < d) one_ne_zero hc hA.le k
  exact ⟨h.1.trans he.1,h.2.trans he.2⟩

end CapBranch

end FlatteningBorderRank.RealExample
end
end
