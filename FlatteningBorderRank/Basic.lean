module

public import SimApprox.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-! # Rank bounds for finite coordinate tensors -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d : ℕ} {m : Fin d → ℕ} {𝕂 : Type}

/-- A sum of at most k product tensors over the original field. -/
def RankLE [Field 𝕂] (k : ℕ) (X : Arr 𝕂 m) : Prop :=
  ∃ s : ℕ, s ≤ k ∧ ∃ v : Fin s → (i : Fin d) → Fin (m i) → 𝕂,
    ∀ a : FullIdx m, X a = ∑ j : Fin s, ∏ i : Fin d, v j i (a i)

/-- Euclidean border rank, with a strictly positive squared error budget. -/
def BorderRankLE [NormedField 𝕂] (k : ℕ) (X : Arr 𝕂 m) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Y : Arr 𝕂 m, RankLE k Y ∧ sqF (X - Y) < η

theorem RankLE.border [NormedField 𝕂] {k : ℕ} {X : Arr 𝕂 m}
    (h : RankLE k X) : BorderRankLE k X := by
  intro η hη
  exact ⟨X, h, by simpa [sqF] using hη⟩

/-- A common bound for positive flattening rank caps. -/
def H (r : ℕ) : ℕ :=
  r ^ (3 * (r - 1)) * Nat.choose (2 * (r - 1)) (r - 1)

/-- The bound obtained by charging two independent directions to each noncommuting axis. -/
def J (r : ℕ) : ℕ :=
  r ^ (2 * (r - 1) + (r - 1) / 2) * Nat.choose (2 * (r - 1)) (r - 1)

@[simp] theorem J_one : J 1 = 1 := by decide

@[simp] theorem H_one : H 1 = 1 := by decide

end FlatteningBorderRank
end
end
