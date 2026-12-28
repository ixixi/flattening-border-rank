module

public import FlatteningBorderRank.Algebra.CapRaw
public import FlatteningBorderRank.Algebra.GapCongruence

/-! # Averaging the coordinates at a fixed Hamming weight -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {m : ℕ}

def capLayer (d m : ℕ) := univ.filter (fun S : Finset (Fin d) => S.card = m)

def capAverage (F : Finset (Fin d) → ℝ) (m : ℕ) : ℝ :=
  (∑ S ∈ capLayer d m, F S) / (capLayer d m).card

def capSpread (F : Finset (Fin d) → ℝ) : ℝ :=
  Real.sqrt (∑ S, (F S - capAverage F S.card)^2)

theorem capLayer_mem {S : Finset (Fin d)} : S ∈ capLayer d m ↔ S.card = m := by
  simp [capLayer]

theorem capLayer_pos (hm : m ≤ d) : (0 : ℝ) < (capLayer d m).card := by
  rw [capLayer, ← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ,
    Fintype.card_fin]
  exact Nat.cast_pos.mpr (Nat.choose_pos hm)

theorem capLayer_le (S : Finset (Fin d)) : S.card ≤ d := by
  simpa using card_le_univ S

theorem capAverage_const (hm : m ≤ d) {F : Finset (Fin d) → ℝ} {a : ℝ}
    (h : ∀ S ∈ capLayer d m, F S = a) : capAverage F m = a := by
  rw [capAverage, sum_congr rfl h, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (capLayer_pos hm).ne']

theorem capAverage_smul (m : ℕ) {F G : Finset (Fin d) → ℝ} {a : ℝ}
    (h : ∀ S ∈ capLayer d m, F S = a * G S) : capAverage F m = a * capAverage G m := by
  rw [capAverage, sum_congr rfl h, ← mul_sum, capAverage, mul_div_assoc]

theorem capSpread_sq (F : Finset (Fin d) → ℝ) :
    capSpread F ^ 2 = ∑ S, (F S - capAverage F S.card)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem capSpread_bound (F : Finset (Fin d) → ℝ) (S : Finset (Fin d)) :
    |F S - capAverage F S.card| ≤ capSpread F := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun T => (F T - capAverage F T.card)^2)
    (fun _ _ => sq_nonneg _) (mem_univ S)

theorem capSpread_decomposition (F : Finset (Fin d) → ℝ) (a : ℕ → ℝ) :
    (∑ S, (F S - a S.card)^2) =
      capSpread F ^ 2 + ∑ S : Finset (Fin d), (capAverage F S.card - a S.card)^2 := by
  have hsum (f : Finset (Fin d) → ℝ) :
      (∑ S, f S) = ∑ m ∈ range (d+1), ∑ S ∈ capLayer d m, f S := by
    simp only [capLayer, sum_filter]
    rw [sum_comm (s := range (d+1))]
    refine sum_congr rfl fun S _ => ?_
    have hm := capLayer_le S
    simp [show S.card < d+1 by omega]
  rw [capSpread_sq, ← sum_add_distrib, hsum, hsum (fun S =>
    (F S - capAverage F S.card)^2 + (capAverage F S.card - a S.card)^2)]
  refine sum_congr rfl fun m hm => ?_
  have hz : (∑ S ∈ capLayer d m, (F S - capAverage F m)) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, capAverage,
      mul_div_cancel₀ _ (capLayer_pos (Nat.le_of_lt_succ (mem_range.mp hm))).ne', sub_self]
  rw [← sub_eq_zero, ← sum_sub_distrib]
  calc
    _ = 2 * (capAverage F m - a m) * ∑ S ∈ capLayer d m, (F S - capAverage F m) := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [capLayer_mem.mp hS]
      ring
    _ = 0 := by rw [hz, mul_zero]

/-- Each slot occurs equally often on a layer. -/
theorem capLayer_center {z : Fin d → ℝ} (hz : ∑ i, z i = 0) (m : ℕ) :
    (∑ S ∈ capLayer d m, ∑ i ∈ S, z i) = 0 := by
  let c (i : Fin d) := ∑ S ∈ capLayer d m, if i ∈ S then (1 : ℝ) else 0
  have h (i j : Fin d) : c i = c j := by
    let e := Equiv.swap i j
    let p := e.finsetCongr
    refine sum_nbij' p p.symm ?_ ?_ (fun _ _ => p.symm_apply_apply _)
      (fun _ _ => p.apply_symm_apply _) ?_
    · intro S hs
      rw [capLayer_mem] at *
      simpa [p] using hs
    · intro S hs
      rw [capLayer_mem] at *
      change (S.map e.symm.toEmbedding).card = m
      simpa using hs
    · intro S _
      change (if i ∈ S then (1 : ℝ) else 0) = if j ∈ S.map e.toEmbedding then 1 else 0
      rw [show j = e i from (Equiv.swap_apply_left _ _).symm]
      simp
  have he (S : Finset (Fin d)) :
      (∑ i ∈ S, z i) = ∑ i, z i * (if i ∈ S then 1 else 0) := by
    simp [mul_ite]
  simp only [he]
  rw [sum_comm]
  by_cases hd : 0 < d
  · let j : Fin d := ⟨0,hd⟩
    simp only [← mul_sum]
    change (∑ i, z i * c i) = _
    simp only [fun i => h i j, ← sum_mul, hz, zero_mul]
  · have : d = 0 := by omega
    subst d
    simp

variable {ι : Type*} {l : Filter ι} {F : ι → Finset (Fin d) → ℝ}

theorem capAverage_tendsto (hm : m ≤ d) {a : ℝ}
    (h : ∀ S : Finset (Fin d), S.card = m → Tendsto (fun n => F n S) l (𝓝 a)) :
    Tendsto (fun n => capAverage (F n) m) l (𝓝 a) := by
  simpa only [capAverage, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (capLayer_pos hm).ne'] using
      (tendsto_finsetSum (capLayer d m) (fun S hS => h S (capLayer_mem.mp hS))).div_const
        ((capLayer d m).card : ℝ)

theorem capSpread_tendsto {a : ℕ → ℝ}
    (h : ∀ S, Tendsto (fun n => F n S) l (𝓝 (a S.card))) :
    Tendsto (fun n => capSpread (F n)) l (𝓝 0) := by
  have hh (S : Finset (Fin d)) : Tendsto
      (fun n => (F n S - capAverage (F n) S.card)^2) l (𝓝 0) := by
    have ha := capAverage_tendsto (F := F) (a := a S.card) (capLayer_le S)
      (fun T hT => hT ▸ h T)
    simpa using ((h S).sub ha).pow 2
  simpa only [capSpread, sum_const_zero, Real.sqrt_zero] using
    (tendsto_finsetSum univ (fun S _ => hh S)).sqrt

theorem capSpread_congr [l.NeBot] {a : ℕ → ℝ}
    (h : ∀ S, Tendsto (fun n => F n S) l (𝓝 (a S.card)))
    {S T : Finset (Fin d)} (hst : S.card = T.card) :
    GapCongr l (fun n => capSpread (F n)) (fun n => F n S) (fun n => F n T) := by
  have hT := h T
  rw [← hst] at hT
  refine ⟨⟨_, h S, hT⟩, Asymptotics.IsBigO.of_bound 2 ?_⟩
  refine Eventually.of_forall fun n => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ capSpread (F n)
    from Real.sqrt_nonneg _)]
  have hh := capSpread_bound (F n) S
  rw [hst] at hh
  exact (abs_sub_le (F n S) (capAverage (F n) T.card) (F n T)).trans (by
    rw [abs_sub_comm _ (F n T), two_mul]
    exact add_le_add hh (capSpread_bound _ _))

end FlatteningBorderRank.RealExample
end
end
