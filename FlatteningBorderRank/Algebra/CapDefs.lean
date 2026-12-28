module

public import FlatteningBorderRank.Algebra.GapSample

/-! # Regular coordinates for the finite-cap problem

Use the sine of the phase and the low-layer errors as independent variables.
The nodes are centered inside the formula. Adding the squared length of the
constant part extends the objective to the full node space.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

abbrev CapVars (k : ℕ) := (Fin k → ℝ) × ((Fin k → ℝ) × ℝ)

def capCenter {k : ℕ} (y : Fin k → ℝ) : Fin k → ℝ :=
  fun j => y j - (∑ i, y i) / (k : ℝ)

def capFlip (k : ℕ) (x : CapVars k) : CapVars k :=
  (x.1, (fun i => (-1 : ℝ) ^ (k-1-i.val) * x.2.1 i, -x.2.2))

def capRev (k : ℕ) (x : CapVars k) : CapVars k :=
  (fun i => -x.1 i.rev, x.2)

/-- Target layers when the phase in degree k is p and that in degree k−1
is nonnegative. -/
def capPhase (k : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  let r := m + 3 * (k-1)
  (-1 : ℝ) ^ (r/2) * if r % 2 = 0 then Real.sqrt (1-p^2) else p

def capLow (k : ℕ) (x : CapVars k) (m : ℕ) : ℝ :=
  capPhase k x.2.2 m + if h : m < k then x.2.1 ⟨m,h⟩ else 0

def capWeight (k : ℕ) (t : ℝ) (x : CapVars k) : Fin k → ℝ :=
  scaledWeight (capCenter x.1) (capLow k x) t

/-- All but the leading coefficient of each scaled Lagrange weight,
with one common power of the step removed. -/
def capRest (k : ℕ) (t : ℝ) (x : CapVars k) (j : Fin k) : ℝ :=
  ∑ r ∈ range (k-1), capLow k x r *
    (Lagrange.basis univ (capCenter x.1) j).coeff r * t ^ (k-2-r)

/-- For m ≥ k, the model layer divided by the square of the step. -/
def capHigh (k : ℕ) (t : ℝ) (x : CapVars k) (m : ℕ) : ℝ :=
  if m = k then ∑ j, capRest k t x j * capCenter x.1 j ^ m
  else t ^ (m-(k+1)) * ∑ j, capWeight k t x j * capCenter x.1 j ^ m

def capQ (d k : ℕ) (x : CapVars k) : ℝ :=
  (∑ i : Fin k, ↑(d.choose i.val) * x.2.1 i ^ 2) + ↑((d-1).choose (k-1)) * x.2.2 ^ 2

def capL (d k : ℕ) (t : ℝ) (x : CapVars k) : ℝ :=
  (∑ m ∈ (range (d+1)).filter (k ≤ ·), ↑(d.choose m) *
    (t^2 * capHigh k t x m ^ 2 - 2 * capPhase k x.2.2 m * capHigh k t x m)) +
    ↑(d.choose (k+1)) * ((∑ i, x.1 i)^2 / (k : ℝ))

/-- A squared constraint, with the factor 1/2 to match the logarithmic
constraint differential at an active index. -/
def capG (d k : ℕ) (t : ℝ) (x : CapVars k) (j : Fin k) : ℝ :=
  (1 - capWeight k t x j ^ 2 * (1 + t^2 * capCenter x.1 j ^ 2)^d) / 2

end FlatteningBorderRank.RealExample
end
end
