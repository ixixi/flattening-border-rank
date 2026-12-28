module

public import FlatteningBorderRank.Algebra.JacobiBasic

/-! # The triangular Chebyshev recursion at odd frequencies -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

/-- Index i corresponds to frequency 2i+1. -/
def jacFreq (i : ℕ) : ℝ := 2*(i:ℝ)+1

def jacRatio (m i j : ℕ) : ℝ :=
  (jacFreq j ^ 2 - jacFreq i ^ 2) / (jacFreq m ^ 2 - jacFreq i ^ 2)

/-- Descend in frequency, starting with the top coefficient 1. -/
def jacC (m : ℕ) (u : ℝ) (i : ℕ) : ℝ :=
  if i < m then
    u * (∑ j ∈ range (m+1), if i < j then jacRatio m i j * jacC m u j else 0) / jacFreq i
  else if i = m then 1 else 0
termination_by m-i

theorem jacFreq_pos (i : ℕ) : 0 < jacFreq i := by unfold jacFreq; positivity

theorem jacFreq_strict : StrictMono jacFreq := by
  intro i j hij
  unfold jacFreq
  linarith [show (i:ℝ) < j by exact_mod_cast hij]

theorem jacC_top (m : ℕ) (u : ℝ) : jacC m u m = 1 := by
  rw [jacC, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

def jacParam (a : ℝ) : ℝ := 1-4*a^2

def jacU (i : ℕ) : ℝ[X] := Chebyshev.U ℝ (2*(i:ℤ))

def jacT (i : ℕ) : ℝ[X] := Chebyshev.T ℝ (2*(i:ℤ)+1)

/-- The primitive of (1-X²)U_{2i}, normalized to vanish at 1. -/
def jacPrimitive (i : ℕ) : ℝ[X] :=
  let n := jacFreq i
  C (n / (n^2-4)) * ((1-X^2)*jacT i + C (2/n^2)*(1-jacT i) +
    C (2/n)*X*(X^2-1)*jacU i)

def jacI (m : ℕ) (a : ℝ) : ℝ[X] :=
  C ((2:ℝ)^(2*m))⁻¹ *
    ∑ i ∈ range (m+1), C (jacC m (jacParam a) i) * jacPrimitive i

/-- The balanced parameter, specified for m ≥ 1. -/
def jacA (m : ℕ) : ℝ :=
  Classical.epsilon fun a => a ∈ Set.Ioo 0 (1/2) ∧ eval (-1) (jacI m a) = 0

end FlatteningBorderRank.RealExample
