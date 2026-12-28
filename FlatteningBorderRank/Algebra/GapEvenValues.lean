module

public import FlatteningBorderRank.Algebra.GapEvenTable

/-! # Rational enclosures for the even node minima

Raise V to the odd power n. Its factors can then be bounded separately
at the two rational endpoints of the interval for the Jacobi parameter.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

variable {m : ℕ} {a b : ℝ}

def jacMass (m : ℕ) (a : ℝ) :=
  ∑ i ∈ range (m+1), jacFreq i * jacC m (jacParam a) i

theorem jacMass_pos (m : ℕ) (ha : a ∈ Set.Icc 0 (1/2)) : 0 < jacMass m a := by
  rw [jacMass, ← jacF_one]
  exact mul_pos (by positivity) (jacF_one_pos m ha)

theorem jacMass_anti (m : ℕ) : AntitoneOn (jacMass m) (Set.Icc 0 (1/2)) := by
  intro a ha b hb hab
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (jacFreq_pos i).le
  rcases (Nat.le_of_lt_succ (mem_range.mp hi)).eq_or_lt with h | h
  · rw [h, jacC_top, jacC_top]
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  exact (jacC_lt (jacParam_nonneg hb) (jacParam_strict ha hb hab) h).le

def jacMoment (m : ℕ) (a : ℝ) :=
  (jacFreq m + 2)/2 - (1-4*a^2)/(2*(jacFreq m-2))

theorem jacMoment_mono (hm : 1 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b) :
    jacMoment m a ≤ jacMoment m b := by
  have h : 0 ≤ jacFreq m - 2 := by
    unfold jacFreq
    linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (by nlinarith [pow_le_pow_left₀ ha hab 2]) (by positivity)) _

def jacValueTest (m : ℕ) (a b : ℝ) :=
  ((2:ℝ)^(2*m) / (2*b*jacMass m a))^2 * jacMoment m a ^ (2*m+1)

theorem jacValueTest_mono (hm : 1 ≤ m) {s t : ℝ}
    (ha : a ∈ Set.Icc 0 (1/2)) (hb : b ∈ Set.Icc 0 (1/2))
    (hab : a ≤ b) (ht : 0 < t) (hst : t ≤ s) (hp : 0 ≤ jacMoment m a) :
    jacValueTest m a s ≤ jacValueTest m b t := by
  have hq := jacMass_pos m hb
  have hd := mul_le_mul (mul_le_mul_of_nonneg_left hst (by norm_num : (0:ℝ) ≤ 2))
    (jacMass_anti m ha hb hab) hq.le (by have := ht.trans_le hst; positivity)
  have hs := ht.trans_le hst
  have := jacMass_pos m ha
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hd) 2)
    (pow_le_pow_left₀ hp (jacMoment_mono hm ha.1 hab) _) (by positivity) (by positivity)

theorem jacV_round (hm : 1 ≤ m) {l r v : ℝ} (h : l < jacA m ∧ jacA m < r)
    (hl : 0 < l) (hr : r ≤ 1/2) (hp : 0 ≤ jacMoment m l) (hv : 0 ≤ v + 1/200000000)
    (h1 : (v - 1/200000000) ^ (2*m+1) < jacValueTest m l r)
    (h2 : jacValueTest m r l < (v + 1/200000000) ^ (2*m+1)) :
    |V (2*m+1+1) - v| < 1/200000000 := by
  have ha := jacA_mem hm
  have ha' := Set.Ioo_subset_Icc_self ha
  have he : V (2*m+1+1) ^ (2*m+1) = jacValueTest m (jacA m) (jacA m) := by
    rw [V_even hm, mul_pow, pow_right_comm, jacScale_pow_scalar hm]
    rfl
  have h₁ := jacValueTest_mono hm (show l ∈ Set.Icc 0 (1/2) from
    ⟨hl.le, h.1.le.trans ha.2.le⟩) ha' h.1.le ha.1 h.2.le hp
  have h₂ := jacValueTest_mono hm ha' (show r ∈ Set.Icc 0 (1/2) from
    ⟨ha.1.le.trans h.2.le, hr⟩) h.2.le hl h.1.le (hp.trans (jacMoment_mono hm hl.le h.1.le))
  rw [← he] at h₁ h₂
  have hg := lt_of_pow_lt_pow_left₀ _ (V_pos (by omega)).le (h1.trans_le h₁)
  have hk := lt_of_pow_lt_pow_left₀ _ hv (h₂.trans_lt h2)
  rw [abs_lt]
  constructor <;> linarith

theorem V_four_rounded : |V 4 - 3.00000000| < 1/200000000 := by norm_num [V_four]

theorem V_six_rounded : |V 6 - 5.57284767| < 1/200000000 := by
  apply jacV_round (by decide : 1 ≤ 2) jacA_bracket_six
  all_goals norm_num [jacValueTest, jacMoment, jacMass, sum_range_succ, jacFreq, jacRatio,
    jacParam, jacC_top, jacC.eq_1 2 _ 0, jacC.eq_1 2 _ 1]

theorem V_eight_rounded : |V 8 - 8.46843784| < 1/200000000 := by
  apply jacV_round (by decide : 1 ≤ 3) jacA_bracket_eight
  all_goals norm_num [jacValueTest, jacMoment, jacMass, sum_range_succ, jacFreq, jacRatio,
    jacParam, jacC_top, jacC.eq_1 3 _ 0, jacC.eq_1 3 _ 1, jacC.eq_1 3 _ 2]

theorem V_ten_rounded : |V 10 - 11.57370968| < 1/200000000 := by
  apply jacV_round (by decide : 1 ≤ 4) jacA_bracket_ten
  all_goals norm_num [jacValueTest, jacMoment, jacMass, sum_range_succ, jacFreq, jacRatio,
    jacParam, jacC_top, jacC.eq_1 4 _ 0, jacC.eq_1 4 _ 1, jacC.eq_1 4 _ 2, jacC.eq_1 4 _ 3]

set_option maxHeartbeats 2000000 in
theorem V_twenty_rounded : |V 20 - 28.63889631| < 1/200000000 := by
  apply jacV_round (by decide : 1 ≤ 9) jacA_bracket_twenty
  all_goals norm_num [jacValueTest, jacMoment, jacMass, sum_range_succ, jacFreq, jacRatio,
    jacParam, jacC_top, jacC.eq_1 9 _ 0, jacC.eq_1 9 _ 1, jacC.eq_1 9 _ 2, jacC.eq_1 9 _ 3,
    jacC.eq_1 9 _ 4, jacC.eq_1 9 _ 5, jacC.eq_1 9 _ 6, jacC.eq_1 9 _ 7, jacC.eq_1 9 _ 8]

end FlatteningBorderRank.RealExample
