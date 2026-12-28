module

public import FlatteningBorderRank.PathBounds
public import Mathlib.Data.Nat.Choose.Central

/-! # Comparing the path counts with the central binomial estimates -/

@[expose] public section
namespace FlatteningBorderRank
open Paths

variable {l r d : ℕ}

theorem pathK_formula (hr : 2 ≤ r) (l : ℕ) :
    2 * l^4 * pathK l r + l^(2*r) = (3*l^2)^r := by
  have h : 4 + (2*(r-1)-2) = 2*r := by omega
  rw [pathK,mul_pow,← pow_mul,← paths_eq,← h,pow_add]
  ring

theorem pathK_binary (hr : 2 ≤ r) : 32 * pathK 2 r + 4^r = 12^r := by
  rw [show (4:ℕ)^r = 2^(2*r) by rw [pow_mul]; rfl]
  exact pathK_formula hr 2

theorem pathK_ratio (hr : 2 ≤ r) (l : ℕ) :
    localK l r * paths r = pathK l r * (l * count r r) := by
  rw [localK,pathK,count,show 2*(r-1)-1 = 2*(r-1)-2+1 by omega,pow_succ,two_mul]
  ring

theorem pathOrderK_ratio (hr : 2 ≤ r) (hd : 2 ≤ d) (l : ℕ) :
    halfOrderK l r d * (2 * paths r) = pathOrderK l r d * (l * count r r) := by
  simp only [halfOrderK,pathOrderK]
  rw [show min d (2*(r-1))-1 = min d (2*(r-1))-2+1 by omega,pow_succ,← count_half hr]
  ring

/-- The ratio of the binomial count to the path count grows strictly from rank three. -/
theorem path_ratio_step (hr : 3 ≤ r) :
    count r r * paths (r+1) < count (r+1) (r+1) * paths r := by
  let n := r-1
  have h : r = n+1 := by omega
  have hs : 3*(n+1) * paths r + (n+1) < 2*(2*n+1)*paths r := by
    have hp : n+1 < paths r := by
      rw [h,paths_succ]
      have := paths_ge n
      omega
    nlinarith only [hp,Nat.mul_le_mul_right (paths r) (show 2 ≤ n by omega)]
  have hd (k : ℕ) : count (k+1) (k+1) = k.centralBinom := by
    rw [count,Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.succ_sub_one]
  rw [paths_succ]
  have e : (n+1) * count (r+1) (r+1) = 2*(2*n+1)*count r r := by
    rw [h,hd,hd,Nat.succ_mul_centralBinom_succ]
  have hp : 0 < count r r := Nat.choose_pos (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := n+1)
  rw [← mul_assoc (n+1) (count (r+1) (r+1)), e]
  linarith only [Nat.mul_lt_mul_of_pos_right hs hp]

theorem path_count_improves (hr : 8 ≤ r) : paths r < count r r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    apply Nat.lt_of_mul_lt_mul_left (a := count r r)
    exact (path_ratio_step (by omega)).trans_le
      (by rw [mul_comm (count r r)]; exact Nat.mul_le_mul_left _ ih.le)

theorem path_binary_improves (hr : 5 ≤ r) : paths r < 2 * count r r := by
  by_cases hb : 8 ≤ r
  · have := path_count_improves hb
    omega
  interval_cases r <;> decide

/-- All crossover cases, including the two ties in binary local dimension. -/
theorem pathK_compare (hl : 2 ≤ l) (hr : 2 ≤ r) :
    (pathK l r < localK l r ↔ 3 ≤ l ∨ 5 ≤ r) ∧
      (pathK l r = localK l r ↔ l = 2 ∧ (r = 2 ∨ r = 4)) := by
  have hp : 0 < l^(2*(r-1)-2) := pow_pos (by omega) _
  rw [pathK, localK, show 2*(r-1)-1 = 2*(r-1)-2+1 by omega,pow_succ,mul_assoc,
    Nat.mul_lt_mul_left hp,Nat.mul_left_cancel_iff hp,show (2*(r-1)).choose (r-1) = count r r by rw [count,two_mul]]
  by_cases h : 5 ≤ r
  · have ht := (path_binary_improves h).trans_le (Nat.mul_le_mul_right _ hl)
    omega
  interval_cases r <;> norm_num [count,Nat.choose,paths] <;> omega

/-- For fixed order the common interpolation and boundary costs cancel. -/
theorem pathOrderK_compare (hl : 2 ≤ l) (hr : 3 ≤ r) (hd : 2 ≤ d) :
    (pathOrderK l r d < halfOrderK l r d ↔
      5 ≤ l ∨ (5 ≤ r ∧ 4 ≤ l) ∨ (6 ≤ r ∧ 3 ≤ l) ∨ 8 ≤ r) ∧
      (pathOrderK l r d = halfOrderK l r d ↔ l = 4 ∧ r = 4) := by
  let t := min d (2*(r-1))
  let m := l^(t-2)*(d-t+1)
  have hm : 0 < m := Nat.mul_pos (pow_pos (by omega) _) (Nat.succ_pos _)
  have he : 2 * halfOrderK l r d = m * (l * count r r) := by
    rw [halfOrderK_double (by omega),orderK]
    change l^(t-1)*(d-t+1)*count r r = _
    rw [show t-1=t-2+1 by dsimp [t]; omega,pow_succ]
    unfold m
    ring
  have hg : 2 * pathOrderK l r d = m * (2 * paths r) := by
    change 2 * (m * paths r) = _
    ring
  rw [← Nat.mul_lt_mul_left (by decide : 0 < 2), ← Nat.mul_left_cancel_iff (by decide : 0 < 2)
    (m := pathOrderK l r d),he,hg,Nat.mul_lt_mul_left hm,Nat.mul_left_cancel_iff hm]
  by_cases h : 8 ≤ r
  · have ht := (Nat.mul_lt_mul_of_pos_left (path_count_improves h) (by decide : 0 < 2)).trans_le
      (Nat.mul_le_mul_right _ hl)
    omega
  interval_cases r <;> norm_num [count,Nat.choose,paths] <;> omega

theorem pathOrderK_two (hl : 2 ≤ l) (hd : 2 ≤ d) :
    (pathOrderK l 2 d < orderK l 2 d ↔ 3 ≤ l) ∧
      (pathOrderK l 2 d = orderK l 2 d ↔ l = 2) := by
  have h : min d (2*(2-1)) = 2 := min_eq_right hd
  have hi : 0 < d-2+1 := Nat.succ_pos _
  simp only [pathOrderK,orderK,h]
  norm_num [count,Nat.choose,paths]
  constructor <;> constructor <;> intro ht
  · by_contra! he
    have : l = 2 := by omega
    subst l; linarith
  · nlinarith [Nat.mul_le_mul_right (d-2+1) ht]
  · by_contra! he
    nlinarith [Nat.mul_le_mul_right (d-2+1) (show 3 ≤ l by omega)]
  · subst l; ring

/-- Exact comparison with expanding on all but one site. -/
theorem pathOrderK_direct (hl : 1 ≤ l) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    let t := min d (2*(r-1))
    (pathOrderK l r d < l^(d-1) ↔ (d-t+1)*paths r < l^(d-t+1)) ∧
      (pathOrderK l r d = l^(d-1) ↔ (d-t+1)*paths r = l^(d-t+1)) := by
  intro t
  have hp : 0 < l^(t-2) := pow_pos hl _
  rw [show d-1 = t-2+(d-t+1) by dsimp [t]; omega,pow_add]
  change (l^(t-2)*(d-t+1)*paths r < _ ↔ _) ∧ (l^(t-2)*(d-t+1)*paths r = _ ↔ _)
  rw [mul_assoc, Nat.mul_lt_mul_left hp,Nat.mul_left_cancel_iff hp]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem pathOrderK_small (hl : 1 ≤ l) (hr : 2 ≤ r) (hd : 2 ≤ d) (ht : d ≤ 2*(r-1)) :
    (pathOrderK l r d < l^(d-1) ↔ paths r < l) ∧
      (pathOrderK l r d = l^(d-1) ↔ paths r = l) := by
  simpa [min_eq_left ht] using pathOrderK_direct hl hr hd


theorem pathK_direct (hl : 1 ≤ l) (hr : 2 ≤ r) (d : ℕ) :
    pathK l r < l^(d-1) ↔ paths r < l^(d+3-2*r) := by
  by_cases hd : 2*r ≤ d+3
  · rw [pathK,show d-1 = 2*(r-1)-2+(d+3-2*r) by omega, pow_add,
      Nat.mul_lt_mul_left (pow_pos hl _)]
  · have h : l^(d-1) ≤ pathK l r := (Nat.pow_le_pow_right hl
      (show d-1 ≤ 2*(r-1)-2 by omega)).trans (Nat.le_mul_of_pos_right _ (by
        linarith [paths_ge r]))
    have he : d+3-2*r = 0 := by omega
    rw [he,pow_zero]
    have := paths_ge r
    omega

theorem pathK_values :
    (localK 2 2,localK 2 3,localK 2 4,localK 2 5,localK 2 8,localK 2 10) =
      (4,48,640,8960,28114944,6372720640) ∧
    (pathK 2 2,pathK 2 3,pathK 2 4,pathK 2 5,pathK 2 8,pathK 2 10) =
      (4,52,640,7744,13434880,1934884864) := by
  have h : (18:ℕ).choose 9 = 48620 :=
    Nat.mul_right_cancel (by decide : 0 < Nat.factorial 9)
      (Nat.mul_right_cancel (by decide : 0 < Nat.factorial 9)
        ((Nat.add_choose_mul_factorial_mul_factorial 9 9).trans (by decide)))
  norm_num [localK,h,pathK,paths]; decide

theorem pathK_32 :
    100469 * pathK 2 32 < 100 * localK 2 32 ∧
      100 * localK 2 32 < 100470 * pathK 2 32 := by
  have h : (62:ℕ).choose 31 = 465428353255261088 :=
    Nat.mul_right_cancel (by decide : 0 < Nat.factorial 31)
      (Nat.mul_right_cancel (by decide : 0 < Nat.factorial 31)
        ((Nat.add_choose_mul_factorial_mul_factorial 31 31).trans (by decide)))
  norm_num [localK,h,pathK,paths]

end FlatteningBorderRank
