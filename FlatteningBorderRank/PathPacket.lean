module

public import FlatteningBorderRank.PathPolar
public import FlatteningBorderRank.Basic
public import Mathlib.Algebra.Polynomial.Coeff

/-! # A path and its evaluations along the Boolean directions -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Finset Polynomial SimApprox Module

variable {K : Type} [Field K] {I : Type} [DecidableEq I]

def affine (s : Finset I) (c b : I → K) : K[X] :=
  ∏ i ∈ s, (C (b i) * X + C (c i))

theorem affine_coeff (s : Finset I) (c b : I → K) (k : ℕ) :
    (affine s c b).coeff k = ∑ t ∈ powersetCard k s,
      (∏ i ∈ t, b i) * ∏ i ∈ s \ t, c i := by
  rw [affine, prod_add, finsetSum_coeff]
  rw [show powersetCard k s = s.powerset.filter (fun t => k = t.card) by
    ext t; simp [eq_comm]]
  rw [sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, ← map_prod, ← map_prod, prod_const, mul_right_comm,
    ← map_mul, coeff_C_mul_X_pow]

def rays (s : Finset I) (c : I → K) (b : I → ℕ → K) (h : ℕ) : K[X] :=
  diff (range h) (fun B => affine s c (fun i => ∑ j ∈ B, b i j))

variable [CharZero K]

theorem rays_coeff (s : Finset I) (c : I → K) (b : I → ℕ → K) {h k : ℕ}
    (hk : k ≤ h) :
    (rays s c b h).coeff k = if k = h then
      ∑ t ∈ powersetCard h s, (∏ i ∈ s \ t, c i) *
        diff t (fun u => ∏ j ∈ range h, ∑ i ∈ u, b i j) else 0 := by
  simp only [rays, diff, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, affine_coeff, Finset.smul_sum,
    ← smul_mul_assoc]
  rw [sum_comm]
  have he (t : Finset I) (ht : t ∈ powersetCard k s) :
      ∑ B ∈ (range h).powerset, sign (range h) B • (∏ i ∈ t, ∑ j ∈ B, b i j) =
        if k = h then diff t (fun u => ∏ j ∈ range h, ∑ i ∈ u, b i j) else 0 := by
    have hh := (mem_powersetCard.mp ht).2
    have hs : t.card ≤ (range h).card := by simpa [hh] using hk
    simpa only [hh, card_range, diff] using diff_swap t (range h) b hs
  by_cases ha : k = h
  · subst k
    rw [ite_eq_left rfl]
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_mul, he t ht, ite_eq_left rfl, mul_comm]
    rfl
  · rw [ite_eq_right ha]
    refine sum_eq_zero fun t ht => ?_
    rw [← sum_mul, he t ht, ite_eq_right ha, zero_mul]

variable {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)}
abbrev Choices (m : Fin d → ℕ) (W : Type) := ∀ i, Fin (m i) → W

def coeffFn (s : Finset (Fin d)) (c : Choices m K) (b : Choices m (ℕ → K))
    (h : ℕ) : Arr K m := fun a =>
  (rays s (fun i => c i (a i)) (fun i => b i (a i)) h).coeff h

omit [CharZero K] in
theorem coeffFn_insert {i : Fin d} (hi : i ∉ s) (c : Choices m K)
    (b : Choices m (ℕ → K)) (h : ℕ) (f : Fin (m i) → K) (a : FullIdx m) :
    coeffFn (insert i s) (Function.update c i f) (Function.update b i (fun _ _ => 0)) h a =
      f (a i) * coeffFn s c b h a := by
  have hh : rays (insert i s) (fun j => Function.update c i f j (a j))
      (fun j => Function.update b i (fun _ _ => 0) j (a j)) h =
      C (f (a i)) * rays s (fun j => c j (a j)) (fun j => b j (a j)) h := by
    simp only [rays, diff, mul_sum, mul_smul_comm]
    refine sum_congr rfl fun B _ => ?_
    congr 1
    simp only [affine, prod_insert hi, Function.update_self, sum_const_zero, map_zero,
      zero_mul, zero_add]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    simp [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
  simp only [coeffFn, hh, coeff_C_mul]

end FlatteningBorderRank.Paths
