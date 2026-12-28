module

public import FlatteningBorderRank.Algebra.RealTorus
public import FlatteningBorderRank.Algebra.RealRelative
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Minima under individual coefficient bounds and the excess identity -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology

variable {d k : ℕ} {c : ℂ} {A : ℝ}

/-- Excess in squared error, in units of the squared amplitude. -/
def gapError (c : ℂ) (k : ℕ) (Y : Arr ℝ (format d)) : ℝ :=
  sqF (T d c - Y) / Complex.normSq c - binTail d k

/-- Each coefficient is bounded after its real factors have unit norm. -/
def gap (d k : ℕ) (c : ℂ) (A : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ (w : Fin k → ℝ) (u : Fin k → Fin d → Circle),
    (∀ j, |w j| ≤ A * ‖c‖) ∧ gapError c k (weightedSum w u) = e}

/-- Here every summand is a signed multiple of a symmetric power. -/
def symGap (d k : ℕ) (c : ℂ) (A : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ (w : Fin k → ℝ) (z : Fin k → Circle),
    (∀ j, |w j| ≤ A * ‖c‖) ∧ gapError c k (weightedSum w (fun j (_ : Fin d) => z j)) = e}

def gapScale (k : ℕ) (A : ℝ) : ℝ := A ^ (-((↑(k-1) : ℝ)⁻¹))

theorem gapScale_pos (k : ℕ) (hA : 0 < A) : 0 < gapScale k A :=
  Real.rpow_pos_of_pos hA _

theorem gapScale_pow (hk : 2 ≤ k) (hA : 0 < A) : gapScale k A ^ (k-1) = A⁻¹ := by
  have hn : (↑(k-1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gapScale, ← Real.rpow_natCast, ← Real.rpow_mul hA.le, neg_mul,
    inv_mul_cancel₀ hn, Real.rpow_neg hA.le, Real.rpow_one]

theorem gapScale_tendsto (hk : 2 ≤ k) : Tendsto (gapScale k) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))

theorem gapScale_sq (k : ℕ) (hA : 0 < A) (x : ℝ) :
    x / gapScale k A ^ 2 = A ^ ((2 : ℝ) / ↑(k-1)) * x := by
  rw [gapScale, ← Real.rpow_two, ← Real.rpow_mul hA.le, neg_mul, Real.rpow_neg hA.le,
    div_inv_eq_mul, div_eq_mul_inv, mul_comm ((↑(k-1) : ℝ)⁻¹), mul_comm]

theorem gapError_relative (hd : 0 < d) (c : ℂ) (k : ℕ) (Y : Arr ℝ (format d)) :
    relSqErr c Y - relTail d k = gapError c k Y / 2 ^ (d-1) := by
  rw [relSqErr, sqF_T hd, relTail, gapError, sub_div, div_div, mul_comm (Complex.normSq c)]

private theorem gap_min_aux {U : Type} [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    (F : U → Fin k → Fin d → Circle) (hF : Continuous F) (c : ℂ) (hA : 0 ≤ A) :
    let E := {e : ℝ | ∃ (w : Fin k → ℝ) (z : U), (∀ j, |w j| ≤ A * ‖c‖) ∧
      gapError c k (weightedSum w (F z)) = e}
    IsLeast E (sInf E) := by
  let W := {w : Fin k → ℝ | ∀ j, w j ∈ Set.Icc (-(A * ‖c‖)) (A * ‖c‖)}
  let S := W ×ˢ (Set.univ : Set U)
  have hW : IsCompact W := isCompact_pi_infinite fun _ => isCompact_Icc
  have hS : IsCompact S := hW.prod isCompact_univ
  have hB : 0 ≤ A * ‖c‖ := by positivity
  have hn : S.Nonempty :=
    ⟨(0, Classical.arbitrary U), fun _ => ⟨neg_nonpos.mpr hB, hB⟩, Set.mem_univ _⟩
  let g (x : (Fin k → ℝ) × U) := gapError c k (weightedSum x.1 (F x.2))
  have hg : Continuous g := by
    simp only [g, gapError, sqF, Pi.sub_apply, weightedSum]
    refine Continuous.sub (Continuous.div_const ?_ _) continuous_const
    refine continuous_finsetSum _ fun a _ => ?_
    apply Continuous.pow
    apply Continuous.norm
    refine Continuous.sub continuous_const ?_
    refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_
    · exact (continuous_apply _).comp continuous_fst
    · refine continuous_finsetProd _ fun i _ => ?_
      exact (dir_cont _).comp ((continuous_apply _).comp
        ((continuous_apply _).comp (hF.comp continuous_snd)))
  obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hn hg.continuousOn
  intro E
  have hl : IsLeast E (g x) := by
    refine ⟨⟨x.1, x.2, fun j => abs_le.mpr (hx.1 j), rfl⟩, ?_⟩
    rintro _ ⟨w, z, hw, rfl⟩
    exact hmin (a := (w,z)) (show (w,z) ∈ S from ⟨fun j => abs_le.mp (hw j), Set.mem_univ _⟩)
  rw [hl.csInf_eq]
  exact hl

theorem gap_min (d k : ℕ) (c : ℂ) (hA : 0 ≤ A) :
    IsLeast {e : ℝ | ∃ (w : Fin k → ℝ) (u : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) ∧ gapError c k (weightedSum w u) = e} (gap d k c A) :=
  gap_min_aux id continuous_id c hA

theorem symGap_min (d k : ℕ) (c : ℂ) (hA : 0 ≤ A) :
    IsLeast {e : ℝ | ∃ (w : Fin k → ℝ) (z : Fin k → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) ∧
        gapError c k (weightedSum w (fun j (_ : Fin d) => z j)) = e} (symGap d k c A) :=
  gap_min_aux (fun (z : Fin k → Circle) j _ => z j) (by fun_prop) c hA

theorem gap_attained (d k : ℕ) (c : ℂ) (hA : 0 ≤ A) :
    ∃ (w : Fin k → ℝ) (u : Fin k → Fin d → Circle), (∀ j, |w j| ≤ A * ‖c‖) ∧
      gapError c k (weightedSum w u) = gap d k c A :=
  (gap_min d k c hA).1

theorem gap_le_symGap (d k : ℕ) (c : ℂ) (hA : 0 ≤ A) : gap d k c A ≤ symGap d k c A := by
  obtain ⟨w, z, hw, he⟩ := (symGap_min d k c hA).1
  exact (gap_min d k c hA).2 ⟨w, fun j _ => z j, hw, he⟩

theorem gap_pos (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) (hA : 0 ≤ A) :
    0 < gap d k c A := by
  obtain ⟨w, u, hw, he⟩ := gap_attained d k c hA
  obtain ⟨δ, hδ, hb⟩ := bounded_weight_gap hk hkd hc (A * ‖c‖) (by positivity)
  rw [← he, gapError, sub_pos, lt_div_iff₀ (Complex.normSq_pos.mpr hc), mul_comm]
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (hb w u hw)

/-- The perpendicular factor is used exactly on the selected subset. -/
def gapWord (S : Finset (Fin d)) : FullIdx (format d) := fun i => if i ∈ S then 1 else 0

def gapCoord (c : ℂ) (u : Fin d → Circle) (Y : Arr ℝ (format d)) (S : Finset (Fin d)) : ℝ :=
  rot (fun i => u i) Y (gapWord S) / ‖c‖

def gapPhase (c : ℂ) (u : Fin d → Circle) (m : ℕ) : ℝ :=
  (c * (∏ i, (u i : ℂ)) * Complex.I ^ m).re / ‖c‖

theorem gapPhase_pair (hc : c ≠ 0) (u : Fin d → Circle) (m : ℕ) :
    gapPhase c u m ^ 2 + gapPhase c u (m+1) ^ 2 = 1 := by
  simp only [gapPhase, div_pow, ← add_div, phase_pair (fun i => Circle.norm_coe (u i)),
    ← Complex.normSq_eq_norm_sq, div_self (Complex.normSq_pos.mpr hc).ne']

theorem gapPhase_two (c : ℂ) (u : Fin d → Circle) (m : ℕ) :
    gapPhase c u (m+2) = -gapPhase c u m := by
  simp only [gapPhase, pow_add, Complex.I_sq, mul_one, mul_neg, Complex.neg_re, neg_div]

theorem gapPhase_abs_le (hc : c ≠ 0) (u : Fin d → Circle) (m : ℕ) :
    |gapPhase c u m| ≤ 1 := by
  nlinarith only [gapPhase_pair hc u m, sq_nonneg (gapPhase c u (m+1)), sq_abs (gapPhase c u m),
    sq_nonneg (|gapPhase c u m| - 1)]

theorem gapWord_weight (S : Finset (Fin d)) : weight (gapWord S) = S.card := by
  simp [weight, gapWord, apply_ite Fin.val]

def gapWordEquiv (d : ℕ) : Finset (Fin d) ≃ FullIdx (format d) where
  toFun := gapWord
  invFun a := Finset.univ.filter (fun i => a i = 1)
  left_inv S := by ext i; simp [gapWord]
  right_inv a := by
    funext i
    simp only [gapWord, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize a i = b
    fin_cases b <;> simp

theorem gap_sum_choose (d k : ℕ) (B : ℝ) :
    (∑ S : Finset (Fin d), if S.card = k then B else 0) = ↑(d.choose k) * B := by
  have he : Finset.univ.filter (fun S : Finset (Fin d) => S.card = k) =
      Finset.powersetCard k Finset.univ := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

theorem gapCoord_square (c : ℂ) (u : Fin d → Circle) (Y : Arr ℝ (format d)) :
    sqF (T d c - Y) / Complex.normSq c =
      ∑ S : Finset (Fin d), (gapCoord c u Y S - gapPhase c u S.card) ^ 2 := by
  rw [← rot_sqF (fun i => Circle.norm_coe (u i)), rot_sub, sqF,
    ← (gapWordEquiv d).sum_comp, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [gapWordEquiv, Equiv.coe_fn_mk, Pi.sub_apply, Real.norm_eq_abs, sq_abs, rot_T,
    gapWord_weight, gapCoord, gapPhase, ← sub_div, div_pow, Complex.normSq_eq_norm_sq]
  rw [sub_sq_comm]

theorem gapError_expansion (hd : 0 < d) (hk : 0 < k) (hc : c ≠ 0)
    (u : Fin d → Circle) (Y : Arr ℝ (format d)) :
    gapError c k Y =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card < k),
        (gapCoord c u Y S - gapPhase c u S.card) ^ 2) +
      ↑((d-1).choose (k-1)) * gapPhase c u k ^ 2 +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => k ≤ S.card),
        (gapCoord c u Y S ^ 2 - 2 * gapPhase c u S.card * gapCoord c u Y S) := by
  let Z := trunc (fun i => u i) c k
  have hn := (Complex.normSq_pos.mpr hc).ne'
  have ht : sqF (T d c - Z) / Complex.normSq c =
      binTail d k + ↑((d-1).choose (k-1)) * gapPhase c u k ^ 2 := by
    rw [trunc_error hd (fun i => Circle.norm_coe (u i)) c hk,
      gapPhase, div_pow, ← Complex.normSq_eq_norm_sq, add_div, mul_div_cancel_left₀ _ hn,
      mul_div_assoc]
  have hz (S : Finset (Fin d)) :
      gapCoord c u Z S = if S.card < k then gapPhase c u S.card else 0 := by
    simp only [gapCoord, Z, rot_trunc (fun i => Circle.norm_coe (u i)),
      gapWord_weight, rot_T, gapPhase, ite_div, zero_div]
  rw [gapError, gapCoord_square c u Y, eq_sub_iff_add_eq.mpr ht.symm, gapCoord_square c u Z,
    Finset.sum_filter, Finset.sum_filter]
  rw [sub_sub_eq_add_sub, add_sub_right_comm, add_right_comm _ (_ * _), add_right_cancel_iff,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hz]
  by_cases hs : S.card < k
  · simp [hs, hs.not_ge]
  · simp [hs, le_of_not_gt hs]
    ring

end FlatteningBorderRank.RealExample
end
end
