module

public import FlatteningBorderRank.Interpolation.Count

/-! # Directions for exact interpolation and the cost of conjugate pairs -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank

variable {k s a b : ℕ}

/-- Fix the first coordinate at one. On a layer of fixed total degree,
forgetting the first exponent is injective. A full grid in one fewer
variable therefore suffices simultaneously for all layers below the cutoff. -/
theorem directions_exist_normalized (hk : 2 ≤ k) (s : ℕ) :
    ∃ g : Grid k s true, ∀ u, g.ξ u ⟨0, by omega⟩ = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨g⟩ := grid_exists (n+1) s
  let tail (p : Fin (n+1) →₀ ℕ) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => p i.succ
  have hdegree (p : Fin (n+1) →₀ ℕ) : p.degree = p 0 + (tail p).degree := by
    change p.sum (fun _ j => j) = p 0 + (tail p).sum (fun _ j => j)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    rfl
  let drop (p : Low (n+2) s) : Low (n+1) s := ⟨tail p.val, by
    have h := p.property
    rw [hdegree] at h
    exact lt_of_le_of_lt (Nat.le_add_left _ _) h⟩
  let ξ (u : g.U) : Fin (n+1) → ℝ := Fin.cons (α := fun _ => ℝ) 1 (g.ξ u)
  have hvalues (u : g.U) (p : Low (n+2) s) : values (ξ u) p = values (g.ξ u) (drop p) := by
    unfold values
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    erw [Fin.prod_univ_succ (n := n)]
    simp only [ξ, Fin.cons_zero, Complex.ofReal_one, one_pow, one_mul, Fin.cons_succ]
    rfl
  refine ⟨⟨g.U, g.card, ξ, fun α => g.A (drop α), fun α β he => ?_⟩, fun _ => rfl⟩
  have heq : drop β = drop α ↔ β = α := by
    refine ⟨fun h => ?_, congrArg drop⟩
    have ht : tail β.val = tail α.val := congrArg Subtype.val h
    have h0 := he rfl
    rw [hdegree, hdegree, ht] at h0
    apply Subtype.ext
    ext i
    cases i using Fin.cases with
    | zero => exact (Nat.add_right_cancel h0).symm
    | succ i => exact DFunLike.congr_fun ht i
  simp_rw [hvalues]
  simp only [g.exact_low _ _ (by simp), heq]

theorem directions_exist (hk : 2 ≤ k) (s : ℕ) : Nonempty (Grid k s true) :=
  let ⟨g, _⟩ := directions_exist_normalized hk s
  ⟨g⟩

theorem count_symm (k s : ℕ) : count k s = count s k := by
  unfold count
  rw [Nat.add_comm, Nat.choose_symm_add]

/-- Adding an independent variable at least doubles the budget while k < s. -/
theorem count_variable_double (hk : 0 < k) (hks : k < s) :
    2 * count k s ≤ count (k+1) s := by
  rw [count_symm k, count_symm (k+1)]
  exact count_double hk hks

theorem count_mono_right (k : ℕ) (h : a ≤ b) : count k a ≤ count k b := by
  rw [count_symm k, count_symm k]
  exact Nat.choose_le_choose _ (Nat.add_le_add_right (Nat.sub_le_sub_right h 1) _)

/-- Pascal's identity writes the full count as a partial sum of direction counts. -/
theorem budget_succ (hk : 2 ≤ k) (s : ℕ) :
    budget k (s + 1) = budget k s + count (k - 1) (s + 1) := by
  rw [budget_pos (Nat.succ_pos s)]
  cases s with
  | zero => simp [count]
  | succ s =>
    rw [budget_pos (Nat.succ_pos s)]
    simp only [count, Nat.succ_sub_one]
    rw [← Nat.add_assoc, Nat.choose_succ_succ, show k - 1 - 1 + (s+1) = k - 1 + s by omega]

theorem direction_le_count (hk : 2 ≤ k) (hs : 0 < s) :
    count (k - 1) s ≤ count k s := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [← budget_pos (r := k) (Nat.succ_pos s), budget_succ hk]
  exact Nat.le_add_left _ _

theorem budget_superadd (hk : 2 ≤ k) (a b : ℕ) :
    budget k a + budget k b ≤ budget k (a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [budget_succ hk, ← Nat.add_assoc, ← Nat.add_assoc, budget_succ hk]
    exact Nat.add_le_add ih (count_mono_right _ (by omega))

theorem budget_sum_le (hk : 2 ≤ k) {ι : Type} (s : ι → ℕ) (S : Finset ι) :
    ∑ i ∈ S, budget k (s i) ≤ budget k (∑ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (Nat.add_le_add_left ih _).trans (budget_superadd hk _ _)

/-- The direction counts have nondecreasing first differences. -/
theorem count_convex (hk : 1 ≤ k) (ha : 0 < a) (hab : a ≤ b) :
    count k (a+1) + count k b ≤ count k a + count k (b+1) := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [count]
  have h₁ := budget_succ hk a
  have h₂ := budget_succ hk b
  rw [budget_pos ha, budget_pos (Nat.succ_pos a)] at h₁
  rw [budget_pos (ha.trans_le hab), budget_pos (Nat.succ_pos b)] at h₂
  have hc := count_mono_right (k-1) (Nat.succ_le_succ hab)
  simp only [Nat.succ_eq_add_one] at h₁ h₂ hc
  omega

theorem count_opposite (hk : 1 ≤ k) (s t : ℕ) (ht : t < s) :
    2 * count k s ≤ count k (s-t) + count k (s+t+1) := by
  induction t with
  | zero =>
    rw [Nat.sub_zero, Nat.add_zero, two_mul]
    exact Nat.add_le_add_left (count_mono_right _ (Nat.le_succ _)) _
  | succ t ih =>
    have hc := count_convex hk (a := s-(t+1)) (b := s+t+1) (by omega) (by omega)
    rw [show s-(t+1)+1 = s-t by omega] at hc
    exact (ih (by omega)).trans hc

/-- One real interpolation of degree (2s−1)M handles a conjugate pair.
At least 2s copies of the direction count fit in the combined budget. -/
theorem direction_pair_cost (hk : 2 ≤ k) (s : ℕ) :
    2 * s * count (k-1) s ≤ budget k (s+s) := by
  have h (t : ℕ) (ht : t ≤ s) :
      budget k (s-t) + 2 * t * count (k-1) s ≤ budget k (s+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h₁ := ih (by omega)
      have h₂ := budget_succ hk (s-(t+1))
      rw [show s-(t+1)+1 = s-t by omega] at h₂
      have h₃ := count_opposite (k := k-1) (by omega) s t ht
      rw [← Nat.add_assoc s, budget_succ hk, Nat.mul_succ, Nat.add_mul]
      omega
  simpa using h s le_rfl

end FlatteningBorderRank
end
end
