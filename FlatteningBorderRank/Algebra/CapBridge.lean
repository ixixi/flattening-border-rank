module

public import FlatteningBorderRank.Algebra.CapChart
public import FlatteningBorderRank.Algebra.CapQuadratic

/-! # From local strictness to the original minimizing parameters -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {t A : ℝ}

theorem capHit_iff (hc : c ≠ 0) (hA : 0 < A) {w b y : Fin k → ℝ}
    {v : Fin k → Fin d → Circle} {e : Equiv.Perm (Fin k)} {u : Fin d → Circle}
    (h : CapAligned c A t w v e u b y) (j : Fin k) :
    |w (e j)| = A * ‖c‖ ↔ b j ^ 2 * (1+t^2*y j ^ 2)^d = 1 := by
  have hn := norm_pos_iff.mpr hc
  have h₁ := mul_pos hA hn
  rw [h.ratio, mul_eq_left₀ h₁.ne']
  rw [← sq_eq_sq₀ (by positivity) zero_le_one, mul_pow, sq_abs, ← pow_mul, mul_comm d,
    pow_mul, Real.sq_sqrt (by positivity), mul_pow, one_pow]

namespace CapBranch
variable (B : CapBranch d k)

theorem injective (hk : 2 ≤ k) :
    ∀ᶠ t in 𝓝 (0:ℝ), Function.Injective (B.X (t^2)).1 := by
  have ht : Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  have hx := (B.analytic.continuousAt.tendsto.comp ht).fst_nhds
  rw [B.base] at hx
  exact hx.eventually (cap_injective_nhds (node_injective (optNodes_den hk)))

theorem upper (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∀ᶠ A in atTop, symGap d k c A ≤ B.F ((gapScale k A)^2) := by
  have ht := gapScale_tendsto hk
  filter_upwards [eventually_gt_atTop 0, ht.eventually (B.injective hk),
    ht.eventually B.phase, ht.eventually B.centered, ht.eventually B.feasible,
    ht.eventually B.value] with A hA hi hp hz hg hv
  rw [hv]
  exact capForward hk hkd hc hA hi hz (by rw [hp]; norm_num) hg

theorem compare (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} {w : ι → Fin k → ℝ}
    {v : ι → Fin k → Fin d → Circle} {u : ι → Fin d → Circle}
    {b y : ι → Fin k → ℝ} {e : Equiv.Perm (Fin k)}
    (ha : Tendsto a l atTop)
    (he : ∀ᶠ n in l, gapError c k (weightedSum (w n) (v n)) = gap d k c (a n))
    (hy : Tendsto y l (𝓝 (optNodes k)))
    (hp : Tendsto (fun n => gapPhase c (u n) (k-1)) l (𝓝 1))
    (hr : ∀ S : Finset (Fin d), S.card < k → Tendsto
      (fun n => gapCoord c (u n) (weightedSum (w n) (v n)) S - gapPhase c (u n) S.card)
      l (𝓝 0))
    (hc' : ∀ᶠ n in l, CapAligned c (a n) (gapScale k (a n)) (w n) (v n) e (u n) (b n) (y n)) :
    ∀ᶠ n in l,
      gapPhase c (u n) (k-1) = 1 ∧
      gap d k c (a n) = B.F ((gapScale k (a n))^2) ∧
      CapAligned c (a n) (gapScale k (a n)) (w n) (v n) e (u n)
        (capWeight k (gapScale k (a n)) (B.X ((gapScale k (a n))^2)))
        (B.X ((gapScale k (a n))^2)).1 := by
  have hs (i : Fin k) : ∃ S : Finset (Fin d), S.card = i.val := by
    obtain ⟨S,_,h⟩ := exists_subset_card_eq
      (show i.val ≤ (univ : Finset (Fin d)).card by simp; omega)
    exact ⟨S,h⟩
  choose S hS using hs
  let E (n : ι) (i : Fin k) :=
    gapCoord c (u n) (weightedSum (w n) (v n)) (S i) - gapPhase c (u n) (S i).card
  let x n : CapVars k := (y n,E n,gapPhase c (u n) k)
  have hE : Tendsto E l (𝓝 0) := tendsto_pi_nhds.mpr fun i => hr (S i) (by rw [hS]; omega)
  have hx : Tendsto x l (𝓝 (optNodes k,0)) :=
    hy.prodMk_nhds (hE.prodMk_nhds (capPhase_tendsto hk hc hp))
  have ht : Tendsto (fun n => gapScale k (a n)) l (𝓝 0) := (gapScale_tendsto hk).comp ha
  filter_upwards [ha.eventually (eventually_gt_atTop 0), he, hc',
    hp.eventually_const_lt zero_lt_one, hy.eventually (cap_injective_nhds
      (node_injective (optNodes_den hk))), (ht.prodMk_nhds hx).eventually B.strict,
    ha.eventually (B.upper hk hkd hc), ht.eventually B.value, ht.eventually B.phase]
      with n hA hmin h hp' hi hstr hub hv hphase
  let t := gapScale k (a n)
  have hn := (gapScale_pos k hA).ne'
  obtain ⟨hb,hg,hcost⟩ := h.inverse hk hkd hc hn hi hp'.le hS
  have heq : x n = B.X (t^2) := by
    by_contra hne
    have hlt := hstr hn hg hne
    rw [hv] at hub
    have hle := (gap_le_symGap d k c hA.le).trans hub
    rw [← hmin, hcost] at hle
    exact hlt.not_ge hle
  have hp0 : gapPhase c (u n) k = 0 :=
    (congrArg (fun x : CapVars k => x.2.2) heq).trans hphase
  have hp1 := capPhase_root hk hc hp'.le
  rw [hp0] at hp1
  refine ⟨by simpa using hp1,?_,?_⟩
  · rw [hv, ← hmin, ← show x n = B.X ((gapScale k (a n))^2) from heq]
    exact hcost
  · rw [← show x n = B.X ((gapScale k (a n))^2) from heq, ← show b n = capWeight k t (x n) from hb]
    exact h

end CapBranch

end FlatteningBorderRank.RealExample
end
end
