module

public import FlatteningBorderRank.Algebra.CapMotion

/-! # The fourth-order coefficient from the limiting nodes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

def capMass (d k : ℕ) : ℝ := 2 * ↑(d.choose (k+1)) * V k / ((k:ℝ)-1)

def capWeightedSquares (d k : ℕ) : ℝ :=
  if k = 3 then 0 else
    (2 * ↑(d.choose (k+1)) * capFourthSum k - capMass d k * V k) / ((k:ℝ)-3)

def capB (d k : ℕ) : ℝ :=
  capFixed d k + capMass d k * (V k/2) + ((d:ℝ)/2-1) * capWeightedSquares d k -
    (↑(d.choose (k+1)) * V k + capMass d k)^2 / (4 * ↑(d.choose (k-1)))

variable {k d : ℕ}

theorem capLinear (hk : 2 ≤ k) (i : Fin k) :
    (∑ j, (optNodes k i - optNodes k j) / (optNodes k i - optNodes k j)) = (k:ℝ)-1 := by
  rw [← sum_erase (a := i) _ (by simp)]
  have h (j) (hj : j ∈ univ.erase i) : (optNodes k i - optNodes k j) /
      (optNodes k i - optNodes k j) = 1 := div_self
    (sub_ne_zero.mpr ((node_injective (optNodes_den hk)).ne (mem_erase.mp hj).1.symm))
  rw [sum_congr rfl h]
  simp [card_erase_of_mem, Nat.cast_sub (show 1 ≤ k by omega)]

theorem capCubic (hk : 2 ≤ k) (i : Fin k) :
    (∑ j, (optNodes k i ^ 3 - optNodes k j ^ 3) / (optNodes k i - optNodes k j)) =
      ((k:ℝ)-3) * optNodes k i ^ 2 + V k := by
  let y := optNodes k
  let g j := y i ^ 2 + y i * y j + y j ^ 2
  have h (j) (hj : j ∈ univ.erase i) :
      (y i ^ 3 - y j ^ 3) / (y i - y j) = g j := by
    apply (div_eq_iff (sub_ne_zero.mpr
      ((node_injective (optNodes_den hk)).ne (mem_erase.mp hj).1.symm))).mpr
    unfold g
    ring
  rw [← sum_erase (a := i) _ (by simp), sum_congr rfl h, sum_erase_eq_sub (mem_univ i)]
  simp only [y, sum_add_distrib, ← mul_sum, optNodes_center hk, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, optNodes_sq hk]
  ring

namespace CapBranch
variable (B : CapBranch d k)

theorem mass (hk : 2 ≤ k) : ∑ i, B.η 0 i = capMass d k := by
  have h := nodeSlope_sum (optNodes k) (B.η 0) (optNodes k)
  simp only [capLinear hk, B.slope, ← sum_mul, mul_assoc, ← sq, ← mul_sum,
    optNodes_sq hk] at h
  have hn : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [capMass, eq_div_iff (by linarith : (k:ℝ)-1 ≠ 0)]
  simpa only [mul_assoc] using h

theorem spread (hk : 2 ≤ k) :
    ∑ i, B.η 0 i * optNodes k i ^ 2 = capWeightedSquares d k := by
  unfold capWeightedSquares
  split
  · next h =>
    subst k
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : capActive i
    · have he : i = 1 := by
        simp only [capActive] at hi
        apply Fin.ext
        simp
        omega
      rw [he, optNodes_three]
      norm_num
    rw [B.inactive i hi, zero_mul]
  · next h =>
    have hc := nodeSlope_sum (optNodes k) (B.η 0) (fun i => optNodes k i ^ 3)
    have he (i : Fin k) : B.η 0 i * (((k:ℝ)-3) * optNodes k i ^ 2 + V k) =
        ((k:ℝ)-3) * (B.η 0 i * optNodes k i ^ 2) + B.η 0 i * V k := by ring
    have hr (i : Fin k) : 2 * ↑(d.choose (k+1)) * optNodes k i * optNodes k i ^ 3 =
        2 * ↑(d.choose (k+1)) * optNodes k i ^ 4 := by ring
    simp only [capCubic hk, B.slope, he, hr, sum_add_distrib, ← mul_sum,
      ← sum_mul, B.mass hk] at hc
    rw [eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast h : (k:ℝ) ≠ 3)), mul_comm,
      eq_sub_iff_add_eq]
    exact hc

theorem correction (hk : 2 ≤ k) :
    ∑ j, B.η 0 j * (V k/2 + ((d:ℝ)/2-1) * optNodes k j ^ 2) =
      capMass d k * (V k/2) + ((d:ℝ)/2-1) * capWeightedSquares d k := by
  rw [← B.mass hk, ← B.spread hk, sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end CapBranch

end FlatteningBorderRank.RealExample
end
end
