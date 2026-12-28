module

public import FlatteningBorderRank.Refinement

/-! # Halving the ordinary rank constant at fixed order -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank

variable {d r l q : ℕ}

/-- The directional budget is half the full central binomial coefficient. -/
theorem count_half (hr : 2 ≤ r) : 2 * count (r-1) r = count r r := by
  rw [two_mul]
  conv => lhs; lhs; rw [count_symm]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [count, show 2 + n - 1 = n + 1 by omega, Nat.succ_sub_one]
  rw [show n+1+(n+1) = (n+1+n)+1 by omega, Nat.choose_succ_succ,
    show n+(n+1) = n+1+n by omega]

/-- Use the smaller count with the same maximal number of readout sites. -/
def halfOrderK (l r d : ℕ) : ℕ :=
  let t := min d (2 * (r-1))
  l ^ (t-1) * (d-t+1) * count (r-1) r

theorem halfOrderK_double (hr : 2 ≤ r) (l d : ℕ) :
    2 * halfOrderK l r d = orderK l r d := by
  simp only [halfOrderK,orderK]
  rw [mul_left_comm, count_half hr]

theorem halfOrderK_pos (hl : 1 ≤ l) (r d : ℕ) : 1 ≤ halfOrderK l r d := by
  unfold halfOrderK
  exact Nat.mul_pos (Nat.mul_pos (pow_pos hl _) (Nat.succ_pos _)) (Nat.choose_pos (by omega))

theorem halfOrderK_cost (hl : 2 ≤ l) (s p : ℕ) (hs : s ≤ r) (hp : 1 ≤ p)
    (hpd : p ≤ d) (hc : p ≤ 2 * (s-1)) :
    l ^ (p-1) * (d-p+1) * count (s-1) s ≤ halfOrderK l r d := by
  apply Nat.mul_le_mul (orderK_mono_sites hl hp (le_min hpd (by omega)) (min_le_left _ _))
  exact (count_mono_right (s-1) hs).trans (by
    rw [count_symm _ r, count_symm (r-1) r]
    exact count_mono_right r (by omega))

/-- Below the prescribed cut cap, the previous bound already suffices. -/
theorem orderK_le_half (hl : 2 ≤ l) (hq : q < r) (hd : 1 ≤ d) (hq' : 2 ≤ q) :
    orderK l q d ≤ halfOrderK l r d := by
  have ht : min d (2*(q-1)) ≤ min d (2*(r-1)) := by omega
  apply Nat.mul_le_mul (orderK_mono_sites hl (by omega) ht (min_le_left _ _))
  exact (count_mono_right q hq.le).trans (by
    rw [count_symm q r, count_symm (r-1) r]
    exact count_mono_right r (by omega))

/-- At small order the direct expansion on all but one site is at least
as strong as the halved uniform bound. -/
theorem support_le_halfOrderK (l : ℕ) (hd : d ≤ 2*(r-1)) :
    l ^ (d-1) ≤ halfOrderK l r d := by
  simp only [halfOrderK,min_eq_left hd,Nat.sub_self,zero_add,mul_one]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))

end FlatteningBorderRank
end
end
