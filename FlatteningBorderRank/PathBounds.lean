module

public import FlatteningBorderRank.PathCount
public import FlatteningBorderRank.HalfOrder

/-! # Numerical budgets for the two separate boundaries -/

@[expose] public section
namespace FlatteningBorderRank

def pathK (l r : ℕ) : ℕ := l ^ (2*(r-1)-2) * Paths.paths r

def pathOrderK (l r d : ℕ) : ℕ :=
  let t := min d (2*(r-1))
  l ^ (t-2) * (d-t+1) * Paths.paths r

end FlatteningBorderRank
