module

public import FlatteningBorderRank.Algebra.RealConcentration

/-! # Exact checks for the order-four and order-one-hundred examples -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology

variable {d k : ℕ}

/-- Sum of the standard basis tensors of a given weight. -/
def layer (d j : ℕ) (a : FullIdx (format d)) : ℝ := if weight a = j then 1 else 0

theorem layer_sqF (d j : ℕ) : sqF (layer d j) = d.choose j := by
  have h := sum_weight d (fun b => if b = j then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range] at h
  have hs (a : FullIdx (format d)) : ‖layer d j a‖ ^ 2 = layer d j a := by
    unfold layer
    split <;> simp
  simp only [sqF, hs]
  simp only [layer, h]
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem rot_one (Y : Arr ℝ (format d)) : rot (fun _ => 1) Y = Y := by
  funext a
  have h (i j : Fin 2) : frame 1 i j = if j = i then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [frame]
  simp [rot, h, Finset.prod_boole, ← funext_iff]

theorem weight_le (a : FullIdx (format d)) : weight a ≤ d := by
  have h : weight a ≤ ∑ _i : Fin d, 1 :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (a i).isLt
  simpa using h

theorem four_state :
    T 4 Complex.I = -layer 4 1 + layer 4 3 ∧
    trunc (fun _ : Fin 4 => 1) Complex.I 2 = -layer 4 1 := by
  have h (a : FullIdx (format 4)) :
      T 4 Complex.I a = (Complex.I * Complex.I ^ weight a).re := by
    simpa [rot_one] using rot_T (fun _ : Fin 4 => 1) Complex.I a
  constructor
  · funext a
    rw [h, Pi.add_apply, Pi.neg_apply, layer, layer]
    have hl := weight_le a
    generalize weight a = j at *
    interval_cases j <;> norm_num [pow_succ]
  rw [trunc]
  simp only [map_one, rot_one]
  funext a
  rw [h, Pi.neg_apply, layer]
  have hl := weight_le a
  generalize weight a = j at *
  interval_cases j <;> norm_num [pow_succ]

theorem four_best :
    BorderRankLE 2 (-layer 4 1) ∧ sqF (T 4 Complex.I - -layer 4 1) = 4 ∧
    sqF (T 4 Complex.I) = 8 ∧
    (∀ Y : Arr ℝ (format 4), BorderRankLE 2 Y → 4 ≤ sqF (T 4 Complex.I - Y)) ∧
    (∀ Y : Arr ℝ (format 4), RankLE 2 Y → 4 < sqF (T 4 Complex.I - Y)) := by
  have h : Complex.normSq Complex.I * binTail 4 2 = 4 := by
    have h' : ∑ j ∈ Finset.Ico 2 4, Nat.choose 3 j = 4 := by decide
    simp [binTail, h']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← four_state.2]
    exact border_trunc (by decide) (fun _ => norm_one) _ _
  · rw [four_state.1, add_sub_cancel_left, layer_sqF]
    norm_num [Nat.choose]
  · rw [sqF_T (by decide)]
    norm_num
  · intro Y hY
    exact h.symm.trans_le (border_lower (by decide) _ hY)
  intro Y hY
  exact h.symm.trans_lt (strict_lower (by decide) (by decide) Complex.I_ne_zero hY)

def realSecant (d : ℕ) (t : ℝ) (a : FullIdx (format d)) : ℝ :=
  if weight a = 0 then 0 else -(t ^ (weight a - 1))

theorem realSecant_formula {t : ℝ} (ht : t ≠ 0) (a : FullIdx (format d)) :
    realSecant d t a = (curve (fun _ => 1) 0 a - curve (fun _ => 1) t a) / t := by
  have h (x : ℝ) : curve (fun _ => 1) x a = x ^ weight a := by
    rw [← rot_curve (u := fun _ => 1) (fun _ => norm_one), rot_one]
  rw [h, h, realSecant]
  cases weight a with
  | zero => simp
  | succ j => simp [pow_succ, neg_div, mul_div_cancel_right₀ _ ht]

theorem realSecant_limit (d : ℕ) :
    Tendsto (realSecant d) (𝓝[≠] (0 : ℝ)) (𝓝 (-layer d 1)) := by
  have h : Continuous (realSecant d) := by
    apply continuous_pi
    intro a
    unfold realSecant
    split <;> fun_prop
  have he : realSecant d 0 = -layer d 1 := by
    funext a
    rw [realSecant, Pi.neg_apply, layer]
    by_cases h0 : weight a = 0
    · simp [h0]
    by_cases h1 : weight a = 1
    · simp [h1]
    simp [h0, h1, zero_pow (show weight a - 1 ≠ 0 by omega)]
  rw [← he]
  exact h.continuousWithinAt

theorem realSecant_rank (hd : 0 < d) {t : ℝ} (ht : t ≠ 0) : RankLE 2 (realSecant d t) := by
  rw [← Fintype.card_fin 2]
  apply rank_of_weighted hd (fun i : Fin 2 => if i = 0 then t⁻¹ else -t⁻¹)
    (fun i _ b => frame 1 0 b + (if i = 0 then 0 else t) * frame 1 1 b)
  intro a
  rw [realSecant_formula ht, Fin.sum_univ_two]
  simp only [curve, ite_true, one_ne_zero, ite_false]
  ring

/-- Each printed percentage is strictly within half a hundredth of a
percentage point. The argument p counts hundredths of a percent. -/
def Rounded (k p : ℕ) : Prop :=
  (2 * (p : ℝ) - 1) / 20000 < Real.sqrt (relTail 100 k) ∧
    Real.sqrt (relTail 100 k) < (2 * (p : ℝ) + 1) / 20000

theorem tail100_certificate (k b : ℕ)
    (h : (∑ j ∈ Finset.Ico k 100, Nat.fast_choose 99 j) = b) :
    relTail 100 k = (b : ℝ) / 2 ^ 99 := by
  rw [relTail, binTail, Nat.choose_eq_fast_choose]
  change ((∑ j ∈ Finset.Ico k 100, Nat.fast_choose 99 j : ℕ) : ℝ) / 2 ^ 99 = _
  rw [h]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem rounded_table :
    Rounded 40 9890 ∧ Rounded 50 7071 ∧ Rounded 55 3968 ∧ Rounded 60 1481 ∧
    Rounded 61 1152 ∧ Rounded 62 878 ∧ Rounded 69 74 ∧ Real.sqrt (relTail 100 100) = 0 := by
  have h1 := tail100_certificate 40 619920664551422298149562432304 (by decide +kernel)
  have h2 := tail100_certificate 50 316912650057057350374175801344 (by decide +kernel)
  have h3 := tail100_certificate 55 99789420718410379413282814816 (by decide +kernel)
  have h4 := tail100_certificate 60 13904635562692402598789170384 (by decide +kernel)
  have h5 := tail100_certificate 61 8406141904371277998282222496 (by decide +kernel)
  have h6 := tail100_certificate 62 4890711532657772106154829584 (by decide +kernel)
  have h7 := tail100_certificate 69 35158404521594419005126496 (by decide +kernel)
  have h8 : relTail 100 100 = 0 := by rw [relTail, binTail_vanish le_rfl, zero_div]
  simp only [Rounded, h1, h2, h3, h4, h5, h6, h7, h8, Real.sqrt_zero, and_true]
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  all_goals first
    | apply Real.lt_sqrt_of_sq_lt; norm_num
    | apply (Real.sqrt_lt (by positivity) (by positivity)).mpr; norm_num

theorem hundred_terms {c : ℂ} (hc : c ≠ 0) : leastTerms 100 c (1/10) = 62 := by
  obtain ⟨_, _, _, _, ⟨hl,_⟩, ⟨_,hu⟩, _⟩ := rounded_table
  have hd : 0 < 100 := by decide
  have hL : (1/10 : ℝ) ^ 2 < relTail 100 61 := by
    by_contra! h
    have ht := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/10)] at ht
    norm_num at hl
    linarith
  have hU : relTail 100 62 < (1/10 : ℝ) ^ 2 := by
    have h := ((Real.sqrt_lt (by unfold relTail binTail; positivity) (by norm_num : (0:ℝ) ≤ 1/10)).mp
      (show Real.sqrt (relTail 100 62) < 1/10 from by norm_num at hu; linarith))
    exact h
  have hl' : ¬ leastTerms 100 c (1/10) ≤ 61 := by
    rw [leastTerms_le_iff hd, feasible_iff hd hc]
    exact fun h => hL.not_ge (h.elim LT.lt.le (fun p => p.1.le))
  have hu' : leastTerms 100 c (1/10) ≤ 62 :=
    (leastTerms_le_iff hd).mpr ((feasible_iff hd hc).mpr (.inl hU))
  omega

end FlatteningBorderRank.RealExample
end
end
