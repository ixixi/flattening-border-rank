module

public import FlatteningBorderRank.Algebra.GapExtrema

/-! # A certificate from a balanced primitive

For a centered nodal polynomial H of degree n+1, let I' = -H.
When I vanishes at both endpoints and has alternating strict signs at
the interior roots, XH+(n+2)I interpolates the optimality multipliers.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Polynomial

variable {n : ℕ} {I H : ℝ[X]} {x : Fin (n+1) → ℝ}

/-- The first two coefficients below the leading term. Shifting by X²
keeps the indices nonnegative even in the empty product. -/
theorem nodal_coeff_pair {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    (X^2 * Lagrange.nodal s y).coeff (s.card+1) = -∑ i ∈ s, y i ∧
    (X^2 * Lagrange.nodal s y).coeff s.card =
      ((∑ i ∈ s, y i)^2 - ∑ i ∈ s, y i ^ 2) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Lagrange.nodal, coeff_X_pow]
  | @insert i s hi ih =>
    have hc : (X^2 * Lagrange.nodal s y).coeff (s.card+2) = 1 := by
      rw [coeff_X_pow_mul, ← Lagrange.natDegree_nodal (v := y) (s := s)]
      exact Lagrange.nodal_monic.coeff_natDegree
    have h : X^2 * Lagrange.nodal (insert i s) y =
        (X - C (y i)) * (X^2 * Lagrange.nodal s y) := by
      rw [Lagrange.nodal, prod_insert hi, Lagrange.nodal]
      ring
    rw [h, sub_mul, card_insert_of_notMem hi, sum_insert hi, sum_insert hi,
      coeff_sub, coeff_sub, coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_C_mul,
      hc, ih.1, ih.2]
    constructor <;> ring

theorem nodal_coeff_first (x : Fin (n+1) → ℝ) :
    (Lagrange.nodal univ x).coeff n = -∑ i, x i := by
  have h := (nodal_coeff_pair univ x).1
  rw [card_univ, Fintype.card_fin, coeff_X_pow_mul] at h
  exact h

theorem nodal_coeff_second (hn : 1 ≤ n) (hx : ∑ i, x i = 0) :
    (∑ i, x i ^ 2) = -2 * (Lagrange.nodal univ x).coeff (n-1) := by
  have h := (nodal_coeff_pair univ x).2
  rw [card_univ, Fintype.card_fin, coeff_X_pow_mul', ite_eq_left (by omega), show n+1-2 = n-1 by omega, hx] at h
  linarith

theorem nodal_center_of_even (hx : StrictAnti x) (hm : H.Monic)
    (hd : H.natDegree = n+1) (hz : ∀ i, H.eval (x i) = 0)
    (he : ∀ t, H.eval (-t) = H.eval t) : ∑ i, x i = 0 := by
  have hy : Function.Injective (fun i => -x i) := fun i j h => hx.injective (neg_injective h)
  have ht := monic_eq_nodal hy hm hd (fun i => (he _).trans (hz i))
  rw [monic_eq_nodal hx.injective hm hd hz] at ht
  have h := congrArg (fun P : ℝ[X] => P.coeff n) ht
  simp only [nodal_coeff_first, sum_neg_distrib] at h
  linarith

def balanceB (n : ℕ) (H I : ℝ[X]) : ℝ[X] := X * H + C ((n:ℝ) + 2) * I

theorem balanceB_degree (hd : derivative I = -H) (hn : H.natDegree = n+1)
    (hc : H.coeff n = 0) : (balanceB n H I).natDegree < n+1 := by
  apply Nat.lt_succ_of_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_ | j) hj
  · omega
  have hI := congrArg (fun P : ℝ[X] => P.coeff j) hd
  simp only [coeff_derivative, coeff_neg] at hI
  rw [balanceB, coeff_add, coeff_X_mul, coeff_C_mul]
  apply mul_right_cancel₀ (show (j:ℝ)+1 ≠ 0 by positivity)
  rw [zero_mul]
  rcases (show n ≤ j by omega).eq_or_lt with h | h
  · subst j
    rw [hc] at hI ⊢
    linear_combination ((n:ℝ)+2) * hI
  rcases (show n+1 ≤ j by omega).eq_or_lt with h | h
  · subst j
    push_cast at hI ⊢
    linear_combination ((n:ℝ)+2) * hI
  have hz : H.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hz] at hI ⊢
  linear_combination ((n:ℝ)+2) * hI

theorem balanceB_deriv (n : ℕ) (hd : derivative I = -H) :
    derivative (balanceB n H I) = X * derivative H - C ((n:ℝ)+1) * H := by
  rw [balanceB, map_add, derivative_mul, derivative_X, derivative_C_mul, hd]
  simp only [map_add, map_one, map_ofNat]
  ring

def balanceMu (x : Fin (n+1) → ℝ) (I : ℝ[X]) (i : Fin (n+1)) : ℝ :=
  ((n:ℝ) + 2) * I.eval (x i) / nodeDen x i

theorem balanceMu_pos (hx : StrictAnti x) {i : Fin (n+1)}
    (hp : 0 < (-1:ℝ)^i.val * I.eval (x i)) : 0 < balanceMu x I i := by
  rw [balanceMu, mul_div_assoc]
  apply mul_pos (by positivity)
  rw [← mul_div_mul_left _ _ (show (-1:ℝ)^i.val ≠ 0 by positivity)]
  exact div_pos hp (nodeDen_sign hx i)

theorem balanceMu_slope (hx : StrictAnti x) (hc : ∑ i, x i = 0)
    (hh : H = Lagrange.nodal univ x) (hd : derivative I = -H) (i : Fin (n+1)) :
    nodeSlope x (balanceMu x I) i = 1 * x i := by
  have hn : H.natDegree = n+1 := by rw [hh, Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have hB := balanceB_degree hd hn (by rw [hh, nodal_coeff_first, hc, neg_zero])
  have hz (j : Fin (n+1)) : H.eval (x j) = 0 := by
    rw [hh, Lagrange.eval_nodal_at_node (mem_univ j)]
  have hv (j : Fin (n+1)) :
      (balanceB n H I).eval (x j) = balanceMu x I j * nodeDen x j := by
    rw [balanceB, eval_add, eval_mul, hz, mul_zero, zero_add, eval_C_mul, balanceMu,
      div_mul_cancel₀ _ (nodeDen_ne_zero hx.injective j)]
  apply mul_left_cancel₀ (nodeDen_ne_zero hx.injective i)
  rw [← nodeSlope_poly hx.injective hB hv, balanceB_deriv n hd, eval_sub, eval_C_mul,
    hz, eval_mul, eval_X, hh, nodeDen_deriv]
  ring

theorem balance_optimal {b : ℝ} (hn : 1 ≤ n) (hb : 0 < b) (hx : StrictAnti x)
    (hc : ∑ i, x i = 0) (hh : H = Lagrange.nodal univ x) (hd : derivative I = -H)
    (hl : I.eval (x 0) = 0) (hr : I.eval (x (Fin.last n)) = 0)
    (hs : ∀ i, ¬(i = 0 ∨ i = Fin.last n) → 0 < (-1:ℝ)^i.val * I.eval (x i))
    (hp : ∀ i, 1 ≤ |nodeDen (fun j => b * x j) i|)
    (ha : ∀ i, ¬(i = 0 ∨ i = Fin.last n) → |nodeDen (fun j => b * x j) i| = 1) :
    (fun j => b * x j) = optNodes (n+1) := by
  have hy : (fun j => b * x j) ∈ nodeSet (n+1) :=
    ⟨fun _ _ h => mul_le_mul_of_nonneg_left (hx.antitone h) hb.le, by rw [← mul_sum, hc, mul_zero], hp⟩
  have he (i : Fin (n+1)) (hi : i = 0 ∨ i = Fin.last n) : balanceMu x I i = 0 := by
    rcases hi with rfl | rfl <;> simp [balanceMu, hl, hr]
  apply nodeSlope_optimal (by omega) hy (div_pos one_pos (sq_pos_of_pos hb))
    (μ := balanceMu x I) _ _ (nodeSlope_scale _ hb (balanceMu_slope hx hc hh hd))
  · intro i
    by_cases hi : i = 0 ∨ i = Fin.last n
    · exact (he i hi).ge
    exact (balanceMu_pos hx (hs i hi)).le
  · intro i
    by_cases hi : i = 0 ∨ i = Fin.last n
    · rw [he i hi, zero_mul]
    rw [ha i hi, Real.log_one, mul_zero]

end FlatteningBorderRank.RealExample
