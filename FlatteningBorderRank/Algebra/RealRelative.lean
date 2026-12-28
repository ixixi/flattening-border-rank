module

public import FlatteningBorderRank.Algebra.RealOptimal

/-! # Relative errors and the exact number of real terms

We realize the fair binomial distribution by the uniform measure on
binary words. The least feasible budget takes account of strictness
at a nonattained threshold.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox

variable {d k : ℕ} {c : ℂ} {ε : ℝ}

def relTail (d k : ℕ) : ℝ := binTail d k / 2 ^ (d-1)

def relSqErr (c : ℂ) (Y : Arr ℝ (format d)) : ℝ := sqF (T d c - Y) / sqF (T d c)

/-- Probability mass of the coordinate sum on a uniform binary word. -/
theorem weight_mass (n j : ℕ) :
    (↑((Finset.univ : Finset (FullIdx (format n))).filter (fun a => weight a = j)).card : ℝ)
      / Fintype.card (FullIdx (format n)) = (n.choose j : ℝ) / 2 ^ n := by
  have h := sum_weight n (fun i => if i = j then 1 else 0)
  simp only [Finset.sum_boole, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range] at h
  rw [h]
  by_cases hj : j < n+1
  · simp [FullIdx, format, hj]
  simp [hj, Nat.choose_eq_zero_of_lt (show n < j by omega)]

theorem weight_tail (hd : 0 < d) (k : ℕ) :
    (↑((Finset.univ : Finset (FullIdx (format (d-1)))).filter
      (fun a => k ≤ weight a)).card : ℝ) / Fintype.card (FullIdx (format (d-1))) =
      relTail d k := by
  have h := sum_weight (d-1) (fun i => if k ≤ i then 1 else 0)
  have hf : (Finset.range d).filter (fun j => k ≤ j) = Finset.Ico k d := by
    ext i
    simp [and_comm]
  simp only [Finset.sum_boole, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Nat.sub_add_cancel hd, hf] at h
  rw [h]
  simp [relTail, binTail, FullIdx, format]

theorem relative_identity (hd : 0 < d) (c : ℂ) (k : ℕ) :
    relTail d k * sqF (T d c) = Complex.normSq c * binTail d k := by
  rw [relTail, sqF_T hd, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm]

theorem relative_pos (hd : 0 < d) (hc : c ≠ 0) : 0 < sqF (T d c) := by
  rw [sqF_T hd]
  exact mul_pos (by positivity) (Complex.normSq_pos.mpr hc)

theorem relative_nonneg (hd : 0 < d) (hc : c ≠ 0) (Y : Arr ℝ (format d)) :
    0 ≤ relSqErr c Y := div_nonneg (sqF_nonneg _) (relative_pos hd hc).le

theorem relative_lower (hd : 0 < d) (hc : c ≠ 0) {Y : Arr ℝ (format d)}
    (hY : BorderRankLE k Y) : relTail d k ≤ relSqErr c Y := by
  rw [relSqErr, le_div_iff₀ (relative_pos hd hc), relative_identity hd]
  exact border_lower hd c hY

theorem relative_sharp (hd : 0 < d) (hc : c ≠ 0) {η : ℝ} (hη : relTail d k < η) :
    ∃ Y : Arr ℝ (format d), RankLE k Y ∧ relSqErr c Y < η := by
  have h := mul_lt_mul_of_pos_right hη (relative_pos hd hc)
  rw [relative_identity hd] at h
  obtain ⟨Y, hY, he⟩ := sharp hd c h
  exact ⟨Y, hY, (div_lt_iff₀ (relative_pos hd hc)).mpr he⟩

theorem relative_glb (hd : 0 < d) (hc : c ≠ 0) (k : ℕ) :
    IsGLB {e : ℝ | ∃ Y : Arr ℝ (format d), RankLE k Y ∧ relSqErr c Y = e} (relTail d k) := by
  constructor
  · rintro _ ⟨Y, hY, rfl⟩
    exact relative_lower hd hc hY.border
  · intro b hb
    by_contra! h
    obtain ⟨Y, hY, he⟩ := relative_sharp hd hc h
    exact he.not_ge (hb (show relSqErr c Y ∈ _ from ⟨Y, hY, rfl⟩))

theorem relative_minimum (hd : 0 < d) (hc : c ≠ 0) (k : ℕ) :
    IsLeast {e : ℝ | ∃ Y : Arr ℝ (format d), BorderRankLE k Y ∧ relSqErr c Y = e}
      (relTail d k) := by
  obtain ⟨Y, hY, he⟩ := best_closure hd c k
  refine ⟨⟨Y, hY, ?_⟩, ?_⟩
  · rw [relSqErr, div_eq_iff (relative_pos hd hc).ne', relative_identity hd, he]
  rintro _ ⟨Z,hZ,rfl⟩
  exact relative_lower hd hc hZ

theorem relative_root (c : ℂ) (Y : Arr ℝ (format d)) :
    Real.sqrt (relSqErr c Y) = Real.sqrt (sqF (T d c - Y)) / Real.sqrt (sqF (T d c)) :=
  Real.sqrt_div (sqF_nonneg _) _

theorem relative_root_glb (hd : 0 < d) (hc : c ≠ 0) (k : ℕ) :
    IsGLB {e : ℝ | ∃ Y : Arr ℝ (format d), RankLE k Y ∧ Real.sqrt (relSqErr c Y) = e}
      (Real.sqrt (relTail d k)) := by
  constructor
  · rintro _ ⟨Y, hY, rfl⟩
    exact Real.sqrt_le_sqrt (relative_lower hd hc hY.border)
  · intro b hb
    by_contra! h
    have h0 := (Real.sqrt_nonneg _).trans_lt h
    have hn : 0 ≤ relTail d k := by unfold relTail binTail; positivity
    obtain ⟨Y, hY, he⟩ := relative_sharp hd hc ((Real.sqrt_lt hn h0.le).mp h)
    exact ((Real.sqrt_lt (relative_nonneg hd hc Y) h0.le).mpr he).not_ge
      (hb (show Real.sqrt (relSqErr c Y) ∈ _ from ⟨Y, hY, rfl⟩))

def Feasible (d : ℕ) (c : ℂ) (ε : ℝ) (k : ℕ) : Prop :=
  ∃ Y : Arr ℝ (format d), RankLE k Y ∧ relSqErr c Y ≤ ε ^ 2

def leastTerms (d : ℕ) (c : ℂ) (ε : ℝ) : ℕ := sInf {k | Feasible d c ε k}

theorem feasible_sqrt (hε : 0 ≤ ε) :
    Feasible d c ε k ↔ ∃ Y : Arr ℝ (format d), RankLE k Y ∧
      Real.sqrt (sqF (T d c - Y)) / Real.sqrt (sqF (T d c)) ≤ ε := by
  simp only [Feasible, ← relative_root, Real.sqrt_le_iff, hε, true_and]

theorem leastTerms_spec (hd : 0 < d) (c : ℂ) (ε : ℝ) :
    IsLeast {k | Feasible d c ε k} (leastTerms d c ε) := by
  have h : Feasible d c ε d :=
    ⟨_, real_rank hd c, by simp [relSqErr, sqF, sq_nonneg]⟩
  exact ⟨Nat.sInf_mem ⟨d, h⟩, fun _ hk => Nat.sInf_le hk⟩

theorem leastTerms_le_iff (hd : 0 < d) :
    leastTerms d c ε ≤ k ↔ Feasible d c ε k := by
  refine ⟨fun h => ?_, fun h => (leastTerms_spec hd c ε).2 h⟩
  obtain ⟨Y, hY, he⟩ := (leastTerms_spec hd c ε).1
  exact ⟨Y, hY.mono h, he⟩

theorem feasible_iff (hd : 0 < d) (hc : c ≠ 0) :
    Feasible d c ε k ↔ relTail d k < ε ^ 2 ∨
      relTail d k = ε ^ 2 ∧ (k = 0 ∨ k = 1 ∨ d ≤ k) := by
  constructor
  · rintro ⟨Y, hY, he⟩
    have hl := relative_lower hd hc hY.border
    rcases (hl.trans he).lt_or_eq with h | h
    · exact .inl h
    right
    have ht : relSqErr c Y = relTail d k := (he.trans_eq h.symm).antisymm hl
    rw [relSqErr, div_eq_iff (relative_pos hd hc).ne', relative_identity hd] at ht
    have := (optimal_attained_iff hd c k).mp ⟨Y, hY, ht⟩
    exact ⟨h, by tauto⟩
  rintro (h | ⟨h, hk⟩)
  · obtain ⟨Y, hY, he⟩ := relative_sharp hd hc h
    exact ⟨Y, hY, he.le⟩
  obtain ⟨Y, hY, he⟩ := (optimal_attained_iff hd c k).mpr (by tauto)
  refine ⟨Y, hY, ?_⟩
  rw [relSqErr, div_le_iff₀ (relative_pos hd hc), ← h, relative_identity hd, he]

/-- Equality at a missing ordinary minimum requires exactly one extra term. -/
theorem leastTerms_next (hc : c ≠ 0) (hk : 2 ≤ k) (hk' : k < d)
    (he : relTail d k = ε ^ 2) : leastTerms d c ε = k+1 := by
  have hd : 0 < d := by omega
  have ht : relTail d (k+1) < relTail d k :=
    div_lt_div_of_pos_right (binTail_strict hk') (by positivity)
  have hl : ¬ leastTerms d c ε ≤ k := by
    rw [leastTerms_le_iff hd, feasible_iff hd hc, he]
    simp only [lt_self_iff_false, false_or, true_and]
    omega
  have hu : leastTerms d c ε ≤ k+1 :=
    (leastTerms_le_iff hd).mpr ((feasible_iff hd hc).mpr (.inl (ht.trans_eq he)))
  omega

end FlatteningBorderRank.RealExample
end
end
