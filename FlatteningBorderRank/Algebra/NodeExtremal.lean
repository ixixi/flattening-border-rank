module

public import FlatteningBorderRank.Algebra.GapCertificate
public import Mathlib.Analysis.Real.Sqrt

/-! # Maximizing the least absolute nodal derivative on a sphere -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

open Polynomial
variable {k : ℕ}

/-- The minimum is over all labelled roots, including repetitions. -/
def leastNodeDerivative (hk : 2 ≤ k) (y : Fin k → ℝ) : ℝ :=
  univ.inf' (show (univ : Finset (Fin k)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩)
    fun j => |eval (y j) (derivative (Lagrange.nodal univ y))|

theorem leastNodeDerivative_ge (hk : 2 ≤ k) (y : Fin k → ℝ) (r : ℝ) :
    r ≤ leastNodeDerivative hk y ↔ ∀ j, r ≤ |nodeDen y j| := by
  simp [leastNodeDerivative,le_inf'_iff,nodeDen_deriv]

theorem leastNodeDerivative_collision (hk : 2 ≤ k) {y : Fin k → ℝ}
    {i j : Fin k} (hne : i ≠ j) (he : y i = y j) : leastNodeDerivative hk y = 0 := by
  have hh : nodeDen y i = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨hne.symm,mem_univ _⟩) (sub_eq_zero.mpr he)
  have hl := (leastNodeDerivative_ge hk y _).mp le_rfl i
  rw [hh,abs_zero] at hl
  exact le_antisymm hl ((leastNodeDerivative_ge hk y _).mpr fun _ => abs_nonneg _)

/-- Every feasible tuple in the closed ball of squared radius V is
automatically centered. -/
theorem node_ball_rigidity (hk : 2 ≤ k) {z : Fin k → ℝ}
    (hz : ∑ j, z j ^ 2 ≤ V k) (hd : ∀ j, 1 ≤ |nodeDen z j|) :
    ∑ j, z j = 0 ∧ ∃ e : Equiv.Perm (Fin k), ∀ j, z j = optNodes k (e j) := by
  let m := (∑ j, z j) / (k:ℝ)
  let w := fun j => z j - m
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm : m * k = ∑ j, z j := div_mul_cancel₀ _ hp.ne'
  have hc : ∑ j, w j = 0 := by
    simp only [w,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_comm,hm,sub_self]
  have hw : ∀ j, 1 ≤ |nodeDen w j| := by
    simpa only [nodeDen,w,sub_sub_sub_cancel_right] using hd
  have he : ∑ j, w j ^ 2 = (∑ j, z j ^ 2) - (k:ℝ)*m^2 := by
    simp only [w,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← hm]
    ring
  have hv := V_le hk hc hw
  rw [he] at hv
  have hm0 : m = 0 := by
    by_contra h
    linarith [mul_pos hp (sq_pos_of_ne_zero h)]
  have hc' : ∑ j, z j = 0 := by rw [← hm,hm0,zero_mul]
  exact ⟨hc',optNodes_perm hk hc' hd (le_antisymm hz (V_le hk hc' hd))⟩

/-- At least one constraint binds, independently of the parity-specific
description of the minimizing tuple. -/
theorem optNodes_tight (hk : 2 ≤ k) : ∃ j, |nodeDen (optNodes k) j| = 1 := by
  by_contra! h
  have ht : ∀ᶠ c in 𝓝 (1:ℝ), ∀ j, 1 < c^(k-1) * |nodeDen (optNodes k) j| := by
    apply eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun c : ℝ => c^(k-1) * |nodeDen (optNodes k) j|) 1 := by
      fun_prop
    exact hc.eventually (lt_mem_nhds (by
      simpa using (optNodes_den hk j).lt_of_ne (h j).symm))
  obtain ⟨c,hc,hc0,hc'⟩ := ((show ∀ᶠ c in 𝓝 (1:ℝ), 0 < c from lt_mem_nhds one_pos).and ht).exists_lt
  have hh : V k ≤ ∑ i, (c * optNodes k i)^2 := by
    apply V_le hk
    · rw [← mul_sum,optNodes_center hk,mul_zero]
    intro j
    rw [nodeDen_scale,abs_mul,abs_of_pos (pow_pos hc0 _)]
    exact (hc' j).le
  simp only [mul_pow,← mul_sum,optNodes_sq hk] at hh
  exact (mul_lt_of_lt_one_left (V_pos hk) (by nlinarith : c^2 < 1)).not_ge hh

/-- Sharp upper bound with no centering, ordering or distinctness
hypothesis. The optimal tuple is forced by the threshold alone. -/
theorem leastNodeDerivative_bound (hk : 2 ≤ k) {y : Fin k → ℝ}
    (hy : ∑ j, y j ^2 = 1) :
    leastNodeDerivative hk y ≤ (Real.sqrt (V k) ^ (k-1))⁻¹ ∧
    (leastNodeDerivative hk y = (Real.sqrt (V k) ^ (k-1))⁻¹ ↔
      ∃ e : Equiv.Perm (Fin k), ∀ j, y j = optNodes k (e j) / Real.sqrt (V k)) ∧
    (leastNodeDerivative hk y = (Real.sqrt (V k) ^ (k-1))⁻¹ → ∑ j, y j = 0) := by
  let r := Real.sqrt (V k)
  have hr : 0 < r := Real.sqrt_pos.mpr (V_pos hk)
  have hp := pow_pos hr (k-1)
  have hd (j : Fin k) : |nodeDen (fun i => r * y i) j| = r^(k-1) * |nodeDen y j| := by
    rw [nodeDen_scale,abs_mul,abs_of_pos hp]
  have hf : (r^(k-1))⁻¹ ≤ leastNodeDerivative hk y ↔
      ∀ j, 1 ≤ |nodeDen (fun i => r*y i) j| := by
    rw [leastNodeDerivative_ge]
    simp only [hd,inv_le_iff_one_le_mul₀ hp,mul_comm (r^(k-1))]
  have hz : ∑ j, (r*y j)^2 ≤ V k := by
    simp only [mul_pow,← mul_sum,hy,mul_one,r,Real.sq_sqrt (V_pos hk).le,le_refl]
  have hub : leastNodeDerivative hk y ≤ (r^(k-1))⁻¹ := by
    by_contra! h
    obtain ⟨_,e,he⟩ := node_ball_rigidity hk hz (hf.mp h.le)
    obtain ⟨i,hi⟩ := optNodes_tight hk
    let j := e.symm i
    have hj : |nodeDen (fun u => r * y u) j| = 1 := by
      rw [funext he,nodeDen_perm,show e j = i from e.apply_symm_apply i,hi]
    have hl := (leastNodeDerivative_ge hk y _).mp le_rfl j
    rw [hd,mul_comm] at hj
    exact (inv_lt_iff_one_lt_mul₀ hp |>.mp (h.trans_le hl)).ne hj.symm
  refine ⟨hub,⟨fun he => ?_,fun h => ?_⟩,fun he => ?_⟩
  · obtain ⟨_,e,he'⟩ := node_ball_rigidity hk hz (hf.mp he.ge)
    exact ⟨e,fun j => (eq_div_iff hr.ne').mpr ((mul_comm _ _).trans (he' j))⟩
  · apply le_antisymm hub
    apply hf.mpr
    obtain ⟨e,he⟩ := h
    have h' : (fun j => r*y j) = fun j => optNodes k (e j) :=
      funext fun j => (mul_comm _ _).trans ((eq_div_iff hr.ne').mp (he j))
    intro j
    rw [h',nodeDen_perm]
    exact optNodes_den hk _
  · have hh := (node_ball_rigidity hk hz (hf.mp he.ge)).1
    rw [← mul_sum] at hh
    exact (mul_eq_zero.mp hh).resolve_left hr.ne'

theorem leastNodeDerivative_max (hk : 2 ≤ k) :
    IsGreatest (leastNodeDerivative hk '' {y : Fin k → ℝ | ∑ j, y j ^ 2 = 1})
      (Real.sqrt (V k) ^ (k-1))⁻¹ := by
  let y := fun j => optNodes k j / Real.sqrt (V k)
  have hy : ∑ j, y j ^2 = 1 := by
    simp only [y,div_pow,Real.sq_sqrt (V_pos hk).le]
    simp only [div_eq_mul_inv,← sum_mul,optNodes_sq hk,
      mul_inv_cancel₀ (V_pos hk).ne']
  refine ⟨⟨y,hy,(leastNodeDerivative_bound hk hy).2.1.mpr
    ⟨Equiv.refl _,fun _ => rfl⟩⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact (leastNodeDerivative_bound hk (y := w) hw).1

end FlatteningBorderRank.RealExample
end
end
