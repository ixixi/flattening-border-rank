module

public import FlatteningBorderRank.Algebra.JacobiIntegral

/-! # The unique balanced Jacobi parameter and alternating test values -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

variable {m : ℕ} {a : ℝ}

theorem jacA_spec (hm : 1 ≤ m) :
    jacA m ∈ Set.Ioo 0 (1/2) ∧ eval (-1) (jacI m (jacA m)) = 0 := by
  apply Classical.epsilon_spec (p := fun a => a ∈ Set.Ioo 0 (1/2) ∧ eval (-1) (jacI m a) = 0)
  exact intermediate_value_Ioo (by norm_num) (jacI_continuous m (-1)).continuousOn
    (show (0:ℝ) ∈ Set.Ioo (eval (-1) (jacI m 0)) (eval (-1) (jacI m (1/2))) from
      ⟨jacI_zero_neg m, jacI_half_neg_one_pos hm⟩)

theorem jacA_mem (hm : 1 ≤ m) : jacA m ∈ Set.Ioo 0 (1/2) := (jacA_spec hm).1

theorem jacI_neg_one (hm : 1 ≤ m) : eval (-1) (jacI m (jacA m)) = 0 := (jacA_spec hm).2

theorem jacA_param_pos (hm : 1 ≤ m) : 0 < jacParam (jacA m) := by
  have h := jacA_mem hm
  unfold jacParam
  nlinarith [h.1, h.2]

theorem jacF_pos (hm : 1 ≤ m) : 0 < eval 1 (jacF m (jacA m)) :=
  jacF_one_pos m (Set.Ioo_subset_Icc_self (jacA_mem hm))

theorem jacA_unique (hm : 1 ≤ m) (ha : a ∈ Set.Icc 0 (1/2)) :
    (∫ x in (-1:ℝ)..1, eval x (jacH m a)) = 0 ↔ a = jacA m := by
  rw [← jacI_integral, ← jacI_neg_one hm]
  exact ⟨fun h => (jacI_strict hm).injOn ha (Set.Ioo_subset_Icc_self (jacA_mem hm)) h,
    fun h => by rw [h]⟩

theorem jacA_balance (hm : 1 ≤ m) :
    ∃! a ∈ Set.Ioo 0 (1/2), (∫ x in (-1:ℝ)..1, eval x (jacH m a)) = 0 := by
  refine ⟨jacA m, ⟨jacA_mem hm, ?_⟩, ?_⟩
  · rw [← jacI_integral, jacI_neg_one hm]
  · exact fun _ ha => (jacA_unique hm (Set.Ioo_subset_Icc_self ha.1)).mp ha.2

theorem jacA_scalar (hm : 1 ≤ m) :
    (∑ i ∈ range (m+1), jacC m (jacParam (jacA m)) i /
      (jacFreq i * (jacFreq i ^ 2 - 4))) = 0 := by
  have h := jacI_neg_one hm
  rw [jacI_scalar] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem jacScalar_strict (hm : 1 ≤ m) :
    StrictMonoOn (fun a => ∑ i ∈ range (m+1), jacC m (jacParam a) i /
      (jacFreq i * (jacFreq i ^ 2 - 4))) (Set.Icc 0 (1/2)) := by
  intro a ha b hb hab
  have h : eval (-1) (jacI m a) < eval (-1) (jacI m b) := jacI_strict hm ha hb hab
  rw [jacI_scalar, jacI_scalar] at h
  exact lt_of_mul_lt_mul_left h (by positivity)

theorem jacI_sign (hm : 1 ≤ m) {i : Fin (2*m+1+1)}
    (hi : ¬(i = 0 ∨ i = Fin.last (2*m+1))) :
    0 < (-1:ℝ)^i.val * eval (chebX (2*m+1) i) (jacI m (jacA m)) := by
  have h := jacI_bounds hm (Set.Ioo_subset_Icc_self (jacA_mem hm)) (jacI_neg_one hm)
    (show chebX (2*m+1) i ∈ Set.Icc (-1) 1 from Chebyshev.node_mem_Icc)
  exact jacI_half_sign hm hi _ h.1 h.2

end FlatteningBorderRank.RealExample
