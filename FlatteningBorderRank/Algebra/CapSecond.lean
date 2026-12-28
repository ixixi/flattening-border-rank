module

public import FlatteningBorderRank.Algebra.CapRegular

/-! # Quadratic increments for real functions at the origin -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

/-- The quadratic increment of f at the origin. -/
def CapSecond (f : ℝ → ℝ) (b : ℝ) : Prop :=
  Tendsto (fun t => (f t - f 0) / t^2) (𝓝[≠] (0:ℝ)) (𝓝 b)

namespace CapSecond

variable {f g : ℝ → ℝ} {b c : ℝ}

theorem lim (h : CapSecond f b) : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 (f 0)) := by
  unfold CapSecond at h
  have h₁ := (h.mul ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := {0}ᶜ) (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id)).pow 2)).add_const (f 0)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h₁
  refine h₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 (show t ≠ 0 from ht)), sub_add_cancel]

theorem const (a : ℝ) : CapSecond (fun _ => a) 0 := by
  simp [CapSecond]

theorem add (hf : CapSecond f b) (hg : CapSecond g c) :
    CapSecond (fun t => f t + g t) (b+c) := by
  unfold CapSecond at *
  exact (hf.add hg).congr fun _ => by ring

theorem sub (hf : CapSecond f b) (hg : CapSecond g c) :
    CapSecond (fun t => f t - g t) (b-c) := by
  unfold CapSecond at *
  exact (hf.sub hg).congr fun _ => by ring

theorem mul (hf : CapSecond f b) (hg : CapSecond g c) :
    CapSecond (fun t => f t * g t) (b*g 0 + f 0*c) := by
  have h := hg.lim
  unfold CapSecond at *
  exact ((hf.mul h).add (hg.const_mul (f 0))).congr fun _ => by ring

theorem div_const (hf : CapSecond f b) (a : ℝ) :
    CapSecond (fun t => f t / a) (b/a) := by
  unfold CapSecond at *
  exact (hf.div_const a).congr fun _ => by ring

theorem pow (hf : CapSecond f b) (n : ℕ) :
    CapSecond (fun t => f t ^ n) (↑n * f 0 ^ (n-1) * b) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih =>
    rw [Nat.succ_sub_one]
    simp only [pow_succ (f _)]
    convert ih.mul hf using 1
    cases n <;> simp
    ring

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ} {B : ι → ℝ}
    (h : ∀ i ∈ s, CapSecond (F i) (B i)) :
    CapSecond (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, B i) := by
  unfold CapSecond at *
  simp only [← sum_sub_distrib, sum_div]
  exact tendsto_finsetSum s h

theorem sq_mul (h : ContinuousAt f 0) :
    CapSecond (fun t => t^2 * f t) (f 0) := by
  unfold CapSecond
  refine (h.continuousWithinAt (s := {0}ᶜ)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (show t ≠ 0 from ht))]

theorem square : CapSecond (fun t => t^2) 1 := by
  simpa using sq_mul (continuousAt_const (y := (1:ℝ)))

theorem high {m : ℕ} (hm : 2 < m) (h : ContinuousAt f 0) :
    CapSecond (fun t => t^m * f t) 0 := by
  have h₁ := sq_mul (show ContinuousAt (fun t => t^(m-2) * f t) 0 from
    (continuousAt_id.pow _).mul h)
  simp only [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm.le, zero_pow (by omega : m-2 ≠ 0),
    zero_mul] at h₁
  exact h₁

end CapSecond

end FlatteningBorderRank.RealExample
end
end
