module

public import FlatteningBorderRank.Algebra.GapEvenExamples
public import FlatteningBorderRank.Algebra.GapRatios
public import FlatteningBorderRank.Algebra.JacobiBalance

/-! # The optimal nodes for an even number of summands -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial Filter Topology

variable {m : ℕ}

theorem jacH_alternation (hm : 1 ≤ m) :
    ∃ x : Fin (2*m+1+1) → ℝ, StrictAnti x ∧ x 0 = 1 ∧ x (Fin.last (2*m+1)) = -1 ∧
      (∀ i, (jacH m (jacA m)).eval (x i) = 0) ∧
      ∀ i, ¬(i = 0 ∨ i = Fin.last (2*m+1)) →
        0 < (-1:ℝ)^i.val * (jacI m (jacA m)).eval (x i) := by
  have hl : chebX (2*m+1) 0 = 1 := by simp [chebX, Chebyshev.node_eq_one]
  have hr : chebX (2*m+1) (Fin.last (2*m+1)) = -1 := by
    simp [chebX, Chebyshev.node_eq_neg_one (show 2*m+1 ≠ 0 by omega)]
  have h := primitive_alternation (chebX_anti (2*m+1)) (jacI_deriv m (jacA m))
    (by rw [hl, jacI_one]) (by rw [hr, jacI_neg_one hm])
    (by simp [hl, jacH]) (by simp [hr, jacH]) (fun _ hi => jacI_sign hm hi)
  rwa [hl, hr] at h

/-- The monic nodal polynomial identifies the whole root set, with no
multiplicities left over. The normalization is the same for every root. -/
theorem optNodes_even (hm : 1 ≤ m) :
    ∃ x : Fin (2*m+1+1) → ℝ, StrictAnti x ∧ x 0 = 1 ∧ x (Fin.last (2*m+1)) = -1 ∧
      (∑ i, x i) = 0 ∧ jacH m (jacA m) = Lagrange.nodal univ x ∧
      optNodes (2*m+1+1) = (fun j => jacScale m * x j) := by
  obtain ⟨x, hx, h0, hn, hz, hs⟩ := jacH_alternation hm
  have hh := monic_eq_nodal hx.injective (jacH_monic _ _) (jacH_natDegree _ _) hz
  have hc := nodal_center_of_even hx (jacH_monic _ _) (jacH_natDegree _ _) hz
    (fun t => by simp [jacH, jacF_even])
  obtain ⟨ha, ha'⟩ := jacA_mem hm
  have hd := jacNodes_abs_den ha (jacF_pos hm) (jacF_even _ _ _) hx h0 hn hh
  refine ⟨x, hx, h0, hn, hc, hh, Eq.symm ?_⟩
  apply balance_optimal (by omega) (jacScale_pos ha (jacF_pos hm)) hx hc hh
    (jacI_deriv m (jacA m)) (by rw [h0, jacI_one]) (by rw [hn, jacI_neg_one hm]) hs
  · intro i
    rw [hd]
    split
    · exact (one_le_inv₀ ha).mpr (by linarith)
    exact le_rfl
  · intro i hi
    rw [hd, ite_eq_right hi]

theorem V_even (hm : 1 ≤ m) :
    V (2*m+1+1) = jacScale m ^ 2 *
      ((jacFreq m + 2)/2 - (1-4*jacA m^2)/(2*(jacFreq m-2))) := by
  obtain ⟨x, _, _, _, hc, hh, he⟩ := optNodes_even hm
  rw [V, he, ← jacH_moment hm hc hh, mul_sum]
  exact sum_congr rfl (fun _ _ => mul_pow _ _ _)

/-- Compute the scale from the same recursion as the balancing condition. -/
theorem jacScale_pow_scalar (hm : 1 ≤ m) :
    jacScale m ^ (2*m+1) = (2:ℝ)^(2*m) /
      (2 * jacA m * ∑ i ∈ range (m+1), jacFreq i * jacC m (jacParam (jacA m)) i) := by
  rw [jacScale_pow (jacA_mem hm).1 (jacF_pos hm), ← jacF_one]
  have := (jacA_mem hm).1
  have := jacF_pos hm
  field_simp

theorem optNodes_weight_even (hm : 1 ≤ m) (i : Fin (2*m+1+1)) :
    |nodeDen (optNodes (2*m+1+1)) i|⁻¹ =
      if i = 0 ∨ i = Fin.last (2*m+1) then jacA m else 1 := by
  obtain ⟨x, hx, h0, hn, _, hh, he⟩ := optNodes_even hm
  rw [he, jacNodes_abs_den (jacA_mem hm).1 (jacF_pos hm) (jacF_even _ _ _) hx h0 hn hh]
  split <;> simp

/-- Equality in the Chebyshev bound holds precisely for odd cardinality. -/
theorem V_eq_cheb_iff {n : ℕ} (hn : 1 ≤ n) :
    V (n+1) = ((n:ℝ)+2) / 2 * ((2:ℝ) ^ (n-1) / n) ^ ((2:ℝ)/n) ↔ Even n := by
  rcases hn.eq_or_lt with rfl | hn
  · norm_num [V_two]
  refine ⟨fun h => ?_, V_odd hn⟩
  by_contra he
  obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
  have ho := optNodes_unique (by omega) (chebNodes_mem hn) ((chebNodes_sq hn).trans h.symm)
  have hm : 1 ≤ m := by omega
  have ha := optNodes_weight_even hm 0
  rw [← ho, chebNodes_abs_den hn] at ha
  norm_num at ha
  linarith [(jacA_mem hm).2]

theorem V_lt_cheb {n : ℕ} (hn : Odd n) :
    V (n+1) < ((n:ℝ)+2) / 2 * ((2:ℝ) ^ (n-1) / n) ^ ((2:ℝ)/n) := by
  have hp : 1 ≤ n := hn.pos
  exact (V_le_cheb hp).lt_of_ne (fun h => Nat.not_even_iff_odd.mpr hn ((V_eq_cheb_iff hp).mp h))

theorem jacA_four : jacA 1 = 1 / Real.sqrt 5 :=
  jacI_four_zero (jacA_mem le_rfl).1 (jacI_neg_one le_rfl)

theorem jacScale_four : jacScale 1 = Real.sqrt 5/2 := by
  obtain ⟨x, _, h0, _, _, _, he⟩ := optNodes_even (m := 1) le_rfl
  have h : optNodes 4 0 = jacScale 1 * x 0 := congrFun he 0
  rw [h0, mul_one, optNodes_four] at h
  exact h.symm

theorem jacA_six : jacA 2 ^ 2 = (91-3*Real.sqrt 609)/70 :=
  jacI_six_zero (jacA_mem (by decide)) (jacI_neg_one (by decide))

/-- Exactly two terms approach the endpoint fraction of the cap, which
is strictly smaller than half. All interior terms approach the full cap. -/
theorem gap_weight_ratios_even {d : ℕ} {c : ℂ} {ι : Type*} {l : Filter ι} {A : ι → ℝ}
    (hm : 1 ≤ m) (hmd : 2*m+1+1 < d) (hc : c ≠ 0)
    {w : ι → Fin (2*m+1+1) → ℝ} {v : ι → Fin (2*m+1+1) → Fin d → Circle}
    (hA : Tendsto A l atTop) (hw : ∀ᶠ n in l, ∀ j, |w n j| ≤ A n * ‖c‖)
    (he : Tendsto (fun n => gapError c (2*m+1+1) (weightedSum (w n) (v n)) /
      gap d (2*m+1+1) c (A n)) l (𝓝 1)) :
    ∃ e : ι → Equiv.Perm (Fin (2*m+1+1)), ∀ j,
      Tendsto (fun n => |w n (e n j)| / (A n * ‖c‖)) l
        (𝓝 (if j = 0 ∨ j = Fin.last (2*m+1) then jacA m else 1)) := by
  obtain ⟨e, hr⟩ := gap_weight_ratios (by omega) hmd hc hA hw he
  exact ⟨e, fun j => by rw [← optNodes_weight_even hm j]; exact hr j⟩

end FlatteningBorderRank.RealExample
