module

public import FlatteningBorderRank.Algebra.CapRegular
public import FlatteningBorderRank.Algebra.CapAligned

/-! # Agreement of the regular chart with the original objective -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology SimApprox

variable {d k : ℕ} {c : ℂ} {t A : ℝ} {x : CapVars k} {u : Fin d → Circle}
  {Y : Arr ℝ (format d)}

theorem capCollect {S : Finset (Finset (Fin d))} {s : Finset ℕ}
    {f : Finset (Fin d) → ℝ} {g : ℕ → ℝ}
    (hs : ∀ I : Finset (Fin d), I ∈ S ↔ I.card ∈ s)
    (hf : ∀ I ∈ S, f I = g I.card) :
    ∑ I ∈ S, f I = ∑ m ∈ s, ↑(d.choose m) * g m := by
  simp only [← gap_sum_choose]
  rw [sum_comm]
  calc
    _ = ∑ I, if I ∈ S then g I.card else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl hf
    _ = _ := sum_congr rfl fun I _ => by simp [hs I]

theorem capChart_cost (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) (ht : t ≠ 0)
    (hi : Function.Injective x.1) (hz : ∑ j, x.1 j = 0)
    (hp : gapPhase c u (k-1) = Real.sqrt (1-x.2.2^2)) (hs : gapPhase c u k = x.2.2)
    (hY : ∀ I : Finset (Fin d), t^(k-1) * gapCoord c u Y I =
      t^I.card * ∑ j, capWeight k t x j * x.1 j ^ I.card) :
    gapError c k Y = capQ d k x + t^2 * capL d k t x := by
  have hf := capPhase_eq hk hp hs
  rw [gapError_expansion (by omega) (by omega) hc u, capQ, capL, hz, zero_pow (by decide : 2 ≠ 0),
    zero_div, mul_zero, add_zero, hs]
  congr 1
  · congr 1
    let g (m : ℕ) : ℝ := (if h : m < k then x.2.1 ⟨m,h⟩ else 0)^2
    refine (capCollect (s := range k) (g := g) (fun I => by simp) ?_).trans ?_
    swap
    · rw [sum_range]
      exact sum_congr rfl fun i _ => by simp [g]
    intro I hI
    have hm := (mem_filter.mp hI).2
    have h : gapCoord c u Y I = capLow k x I.card := by
      apply mul_left_cancel₀ (pow_ne_zero (k-1) ht)
      rw [hY, capWeight, capCenter_eq hz, capMoments hi t hm, mul_left_comm, ← pow_add,
        Nat.add_sub_of_le (by omega : I.card ≤ k-1), mul_comm]
    simp only [h, capLow, hf, g, dite_eq_left hm, add_sub_cancel_left]
  · rw [mul_sum]
    refine capCollect (s := (range (d+1)).filter (k ≤ ·)) (fun I => ?_) (g := fun m =>
      t^2 * (t^2 * capHigh k t x m ^ 2 - 2 * capPhase k x.2.2 m * capHigh k t x m)) ?_ |>.trans ?_
    · have hu : I.card ≤ d := by simpa using card_le_univ I
      simp [show I.card < d+1 by omega]
    · intro I hI
      have hm := (mem_filter.mp hI).2
      have hh := capHigh_factor hk t hi hm
      rw [capCenter_eq hz] at hh
      have h : gapCoord c u Y I = t^2 * capHigh k t x I.card := by
        apply mul_left_cancel₀ (pow_ne_zero (k-1) ht)
        rw [hY, ← hh, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k-1 ≤ I.card)]
      rw [h, hf]
      ring
    · exact sum_congr rfl fun _ _ => by ring

theorem capForward (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) (hA : 0 < A)
    (hi : Function.Injective x.1) (hz : ∑ j, x.1 j = 0) (hp : |x.2.2| ≤ 1)
    (hg : ∀ j, 0 ≤ capG d k (gapScale k A) x j) :
    symGap d k c A ≤ capQ d k x + (gapScale k A)^2 * capL d k (gapScale k A) x := by
  obtain ⟨z,hc₁,hc₂⟩ := capFrame (d := d) (k := k) (by omega) (by omega) hc hp
  let t := gapScale k A
  have ht : 0 < t := gapScale_pos k hA
  have hcap (j) : capWeight k t x j ^ 2 * (1 + t^2 * x.1 j ^ 2)^d ≤ 1 := by
    have hj := hg j
    rw [capG, capCenter_eq hz] at hj
    unfold t
    linarith
  obtain ⟨w,v,_,hw,hY⟩ := capConstruct hc hA ht (gapScale_pow hk hA) z hcap
  exact (symGap_min d k c hA.le).2
    ⟨w,v,hw,capChart_cost hk hkd hc ht.ne' hi hz hc₁ hc₂ hY⟩

theorem capPhase_root (hk : 2 ≤ k) (hc : c ≠ 0) (hp : 0 ≤ gapPhase c u (k-1)) :
    gapPhase c u (k-1) = Real.sqrt (1-gapPhase c u k^2) := by
  have he := gapPhase_pair hc u (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
  rw [← eq_sub_of_add_eq he, Real.sqrt_sq hp]

theorem CapAligned.inverse {w b y : Fin k → ℝ} {v : Fin k → Fin d → Circle}
    {e : Equiv.Perm (Fin k)} (h : CapAligned c A t w v e u b y)
    (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) (ht : t ≠ 0)
    (hi : Function.Injective y) (hp : 0 ≤ gapPhase c u (k-1))
    {S : Fin k → Finset (Fin d)} (hS : ∀ i, (S i).card = i.val) :
    let x : CapVars k := (y,fun i => gapCoord c u (weightedSum w v) (S i) -
      gapPhase c u (S i).card,gapPhase c u k)
    b = capWeight k t x ∧ (∀ j, 0 ≤ capG d k t x j) ∧
      gapError c k (weightedSum w v) = capQ d k x + t^2 * capL d k t x := by
  intro x
  have hz : ∑ j, x.1 j = 0 := h.center
  have hr : gapPhase c u (k-1) = Real.sqrt (1-x.2.2^2) := capPhase_root hk hc hp
  have hb : b = capWeight k t x := by
    rw [capWeight, capCenter_eq hz]
    refine capWeight_unique (y := y) hi fun m hm => ?_
    let i : Fin k := ⟨m,hm⟩
    have hl : capLow k x m = gapCoord c u (weightedSum w v) (S i) := by
      simp only [capLow, x, dite_eq_left hm, capPhase_eq hk (capPhase_root hk hc hp) rfl,
        hS, add_sub_cancel, i]
    have he := h.coord (S i)
    rw [hS] at he
    apply mul_left_cancel₀ (pow_ne_zero m ht)
    rw [hl, mul_left_comm (t^m), ← pow_add, Nat.add_sub_of_le (by omega : m ≤ k-1), mul_comm _ (t^(k-1))]
    exact he.symm
  refine ⟨hb,fun j => ?_, capChart_cost hk hkd hc ht hi hz hr rfl ?_⟩
  · rw [capG, capCenter_eq hz, ← hb]
    exact div_nonneg (sub_nonneg.mpr (h.cap j)) (by norm_num)
  · rw [← hb]
    exact h.coord

theorem capPhase_tendsto {ι : Type*} {l : Filter ι} {u : ι → Fin d → Circle}
    (hk : 2 ≤ k) (hc : c ≠ 0) (hp : Tendsto (fun a => gapPhase c (u a) (k-1)) l (𝓝 1)) :
    Tendsto (fun a => gapPhase c (u a) k) l (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ)) |>.sub (hp.pow 2)).sqrt
  norm_num at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ht.congr' (Eventually.of_forall fun a => ?_)
  have he := gapPhase_pair hc (u a) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
  simp only [← eq_sub_of_add_eq' he, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

end FlatteningBorderRank.RealExample
end
end
