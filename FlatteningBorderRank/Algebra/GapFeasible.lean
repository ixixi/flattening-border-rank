module

public import FlatteningBorderRank.Algebra.GapStability
public import FlatteningBorderRank.Algebra.GapCertificate

/-! # Perturbation to exactly feasible centered nodes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

variable {d k : ℕ} {ι : Type*} {l : Filter ι} {s : ι → ℝ}
  {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ} {σ : ℝ}

namespace MomentCongr

theorem denominator [l.NeBot] (h : MomentCongr l s b x σ) (hkd : k ≤ d)
    (hb : ∀ j, GapCongr l s (fun n => b n j) (fun n => b n j))
    {y : ι → Fin k → ℝ} (hx : ∀ j i, GapCongr l s (fun n => x n j i) (fun n => y n j))
    (j : Fin k) :
    GapCongr l s (fun n => b n j * nodeDen (y n) j) (fun _ => σ) := by
  let f := Fin.castLE hkd
  have hp := GapCongr.prod (univ.erase j) fun a _ => (hx j (f a)).sub (hx a (f a))
  exact ((hb j).mul hp).symm.trans (h.isolate _ (Fin.castLE_injective hkd))

/-- A common error constant works at every node. A dilation by 1 + 2Ls
then restores all product constraints when Ls is at most one half. -/
theorem feasible [l.NeBot] (h : MomentCongr l s b x σ) (hs : |σ| = 1)
    (hk : 2 ≤ k) (hkd : k ≤ d) (ht : Tendsto s l (𝓝 0)) (hp : ∀ᶠ n in l, 0 ≤ s n)
    (hb : ∀ j, GapCongr l s (fun n => b n j) (fun n => b n j))
    (ha : ∀ᶠ n in l, ∀ j, |b n j| ≤ 1)
    (hc : ∀ i, GapCongr l s (fun n => ∑ j, x n j i) (fun _ => 0)) :
    ∃ z : ι → Fin k → ℝ, (∀ n, ∑ j, z n j = 0) ∧
      (∀ᶠ n in l, ∀ j, 1 ≤ |nodeDen (z n) j|) ∧
      (∀ j i, GapCongr l s (fun n => x n j i) (fun n => z n j)) ∧
      ∀ j, GapCongr l s (fun n => b n j) (fun n => σ * (nodeDen (z n) j)⁻¹) := by
  have hσ : σ ≠ 0 := abs_ne_zero.mp (hs.trans_ne one_ne_zero)
  obtain ⟨y, hy, hx⟩ := h.centered hσ (by omega) hkd hc
  choose C hC he using fun j => (h.denominator hkd hb hx j).symm.bound hp
  let L := ∑ j, C j
  have hL : 0 ≤ L := sum_nonneg (fun j _ => hC j)
  let r (n : ι) := 1 + 2 * L * s n
  let z (n : ι) (j : Fin k) := r n * y n j
  have hsmall : ∀ᶠ n in l, L * s n < 1 / 2 :=
    (ht.const_mul L).eventually_lt_const (by norm_num)
  have hden : ∀ᶠ n in l, ∀ j, 1 ≤ |nodeDen (z n) j| := by
    filter_upwards [hp, hsmall, ha, eventually_all.mpr he] with n hsn hln han hen j
    have he' := (abs_sub_abs_le_abs_sub σ (b n j * nodeDen (y n) j)).trans (hen j)
    rw [hs, abs_mul] at he'
    have hlow : 1 - L * s n ≤ |nodeDen (y n) j| := by
      have hj : C j ≤ L := single_le_sum (fun i _ => hC i) (mem_univ j)
      linarith only [he', mul_le_mul_of_nonneg_right hj hsn,
        mul_le_of_le_one_left (abs_nonneg (nodeDen (y n) j)) (han j)]
    have hr : 1 ≤ r n := le_add_of_nonneg_right (by positivity)
    have hr' : r n ≤ r n ^ (k-1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hr (show 1 ≤ k-1 by omega)
    unfold z
    rw [nodeDen_scale, abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hr) _)]
    refine le_trans ?_ (mul_le_mul hr' hlow (by linarith only [hln]) (by linarith only [hr', hr]))
    unfold r
    linarith only [mul_nonneg (mul_nonneg hL hsn)
      (show 0 ≤ 1 - 2 * (L * s n) by linarith only [hln])]
  have hr : GapCongr l s (fun _ => 1) r := by
    have h0 : GapCongr l s s (fun _ => 0) :=
      GapCongr.small ht 1 (hp.mono fun _ hn => by simp [abs_of_nonneg hn]) hp
    simpa only [mul_zero, add_zero] using
      ((GapCongr.const 1).add ((GapCongr.const (2 * L)).mul h0)).symm
  have hz (j i) : GapCongr l s (fun n => x n j i) (fun n => z n j) := by
    simpa only [one_mul] using hr.mul (hx j i)
  refine ⟨z, fun n => ?_, hden, hz, ?_⟩
  · simp only [z, ← mul_sum, hy, mul_zero]
  intro j
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨a, _, hlim⟩ :=
    (GapCongr.prod (univ.erase j) fun p _ => (hz j i).sub (hz p i)).limit
  have hd : Tendsto (fun n => nodeDen (z n) j) l (𝓝 a) := hlim
  have hn : a ≠ 0 := abs_ne_zero.mp
    (lt_of_lt_of_le zero_lt_one (ge_of_tendsto hd.abs (hden.mono fun _ hn => hn j))).ne'
  refine GapCongr.cancel (p := fun n => nodeDen (z n) j) ?_ hd hn
  refine (h.denominator hkd hb hz j).congr .rfl ?_
  filter_upwards [hd.eventually_ne hn] with n hn
  exact (inv_mul_cancel_right₀ hn σ).symm

end MomentCongr
end FlatteningBorderRank.RealExample
end
end
