module

public import FlatteningBorderRank.Lower
public import Mathlib.Data.Finset.Powerset

/-! # Dimension obstructions with fixed local supports

One may count just a prescribed subset of the entries, while testing
border rank against arbitrary approximants on the entire array.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.LocalLower
open SimApprox MvPolynomial

variable {d k n r : ℕ}

abbrev format (d n : ℕ) : Fin d → ℕ := fun _ => n
abbrev Param (d n k : ℕ) := Fin k × Option (Fin d × Fin n)
abbrev Factors (d n k : ℕ) := Fin k × Fin d × Fin (n+1)

/-- All factors have leading entry one, with one scalar for the whole product. -/
def chart (a : Fin d → Fin (n+1)) : MvPolynomial (Param d n k) ℂ :=
  ∑ t : Fin k, X (t, none) * ∏ i : Fin d,
    Fin.cons (α := fun _ => MvPolynomial (Param d n k) ℂ) 1
      (fun j => X (t, some (i,j))) (a i)

def full (a : Fin d → Fin (n+1)) : MvPolynomial (Factors d n k) ℂ :=
  ∑ t : Fin k, ∏ i : Fin d, X (t,i,a i)

theorem normalize (x : Factors d n k → ℂ) (hx : ∀ j, x j ≠ 0) :
    ∃ y : Param d n k → ℂ, ∀ a : Fin d → Fin (n+1),
      eval x (full a) = eval y (chart a) := by
  let y : Param d n k → ℂ := fun (t, j) => match j with
    | none => ∏ i, x (t,i,0)
    | some (i,b) => x (t,i,b.succ) / x (t,i,0)
  refine ⟨y, fun a => ?_⟩
  simp only [full, chart, map_sum, map_mul, map_prod, eval_X]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ = (∏ i, x (t,i,0)) * _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases a i using Fin.cases <;> simp [y, mul_div_cancel₀ _ (hx _)]

theorem relation_full {S : Finset (Fin d → Fin (n+1))} {p : MvPolynomial S ℂ}
    (hp : aeval (fun a : S => chart (k := k) a.val) p = 0) :
    aeval (fun a : S => full (k := k) a.val) p = 0 := by
  apply MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ)
    (fun _ => (Set.finite_singleton _).infinite_compl)
  intro x hx
  obtain ⟨y, hy⟩ := normalize x (fun j => hx j (Set.mem_univ _))
  have he (a : S) : aeval x (full a.val) = aeval y (chart a.val) := hy _
  change aeval x _ = aeval x 0
  rw [comp_aeval_apply, funext he, ← comp_aeval_apply, hp, map_zero, map_zero]

theorem relation_rank (hd : 0 < d) {S : Finset (Fin d → Fin (n+1))} {p : MvPolynomial S ℂ}
    (hp : aeval (fun a : S => full (k := k) a.val) p = 0)
    {Y : Arr ℂ (format d (n+1))} (h : RankLE k Y) :
    eval (fun a : S => Y a.val) p = 0 := by
  obtain ⟨l, hl, v, hv⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  let x : Factors d n (l+j) → ℂ := fun (t,i,b) =>
    Fin.addCases (motive := fun _ => ℂ) (fun t => v t i b) (fun _ => 0) t
  have hx (a : S) : aeval x (full a.val) = Y a.val := by
    rw [hv, full, map_sum, Fin.sum_univ_add]
    simp [x, map_prod, hd.ne']
  change aeval (fun a : S => Y a.val) p = 0
  rw [← funext hx, ← comp_aeval_apply, hp, map_zero]

theorem continuous_eval {ι : Type} (p : MvPolynomial ι ℂ) :
    Continuous (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

/-- A relation on selected entries persists under limits of full rank-k sums. -/
theorem relation_border (hd : 0 < d) {S : Finset (Fin d → Fin (n+1))} {p : MvPolynomial S ℂ}
    (hp : aeval (fun a : S => full (k := k) a.val) p = 0)
    {Y : Arr ℂ (format d (n+1))} (h : BorderRankLE k Y) :
    eval (fun a : S => Y a.val) p = 0 := by
  by_contra hn
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp
    ((continuous_eval p).continuousAt (x := fun a : S => Y a.val)) _ (norm_pos_iff.mpr hn)
  obtain ⟨Z, hZ, he⟩ := h _ (pow_pos hδ 2)
  have hclose : dist (fun a : S => Z a.val) (fun a : S => Y a.val) < δ := by
    rw [dist_comm, dist_pi_lt_iff hδ]
    intro a
    rw [dist_eq_norm]
    have ha : ‖Y a.val - Z a.val‖ ^ 2 ≤ sqF (Y - Z) :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖(Y-Z) i‖) (Finset.mem_univ a.val)
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (ha.trans_lt he)
  have hh := hdist hclose
  simp [relation_rank hd hp hZ] at hh

theorem obstruction (hd : 0 < d) {S : Finset (Fin d → Fin (n+1))}
    (hk : k * (d*n+1) < S.card) :
    ∃ p : MvPolynomial S ℂ, p ≠ 0 ∧ ∀ Y : Arr ℂ (format d (n+1)), BorderRankLE k Y →
      eval (fun a : S => Y a.val) p = 0 := by
  have hc : Fintype.card (Param d n k) < Fintype.card S := by
    simpa only [Param, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_coe] using hk
  obtain ⟨p, hne, hp⟩ := Cube.relation (fun a : S => chart (k := k) a.val) hc
  exact ⟨p, hne, fun _ => relation_border hd (relation_full hp)⟩

theorem nonzero_on_grid {ι : Type} {p : MvPolynomial ι ℂ} (hne : p ≠ 0) :
    ∃ Z : ι → ℕ, eval (fun i => (Z i : ℂ)) p ≠ 0 := by
  by_contra! h
  apply hne
  refine MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℂ))
    (fun _ => Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))) ?_
  intro x hx
  choose Z hz using fun i => hx i (Set.mem_univ i)
  rw [← funext hz, map_zero]
  exact h Z

/-- Free entries on any sufficiently large support suffice. Natural coefficients work. -/
theorem supported (hd : 0 < d) {S : Finset (Fin d → Fin (n+1))}
    (hk : k * (d*n+1) < S.card) :
    ∃ Y : Arr ℕ (format d (n+1)), (∀ a, a ∉ S → Y a = 0) ∧
      ¬ BorderRankLE (m := format d (n+1)) k (fun a => (Y a : ℂ)) := by
  obtain ⟨p,hne,hp⟩ := obstruction hd hk
  obtain ⟨Z, hz⟩ := nonzero_on_grid hne
  let Y : Arr ℕ (format d (n+1)) := fun a => if ha : a ∈ S then Z ⟨a,ha⟩ else 0
  refine ⟨Y, fun a ha => by simp [Y, ha], fun h => hz ?_⟩
  have he (a : S) : (Y a.val : ℂ) = (Z a : ℂ) := by simp [Y, a.property]
  rw [← funext he]
  exact hp (fun a => (Y a : ℂ)) h

theorem allCuts {𝕂 : Type} [Field 𝕂] (hn : 1 ≤ n) (Y : Arr 𝕂 (format d n)) :
    AllCuts (n ^ (d/2)) Y := by
  have small (S : Finset (Fin d)) (h : S.card ≤ d/2) :
      Fintype.card (Coord (format d n) S) ≤ n ^ (d/2) := by
    rw [Fintype.card_pi]
    simp only [format, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    exact Nat.pow_le_pow_right hn h
  intro S
  by_cases hs : S.card ≤ d/2
  · exact (flat S Y).rank_le_card_height.trans (small S hs)
  exact (flat S Y).rank_le_card_width.trans (small Sᶜ (by
    rw [Finset.card_compl, Fintype.card_fin]
    omega))

theorem singleton {𝕂 : Type} [Field 𝕂] (Y : Arr 𝕂 (format d n)) (i : Fin d) :
    (flat {i} Y).rank ≤ n := by
  refine (flat {i} Y).rank_le_card_height.trans ?_
  rw [Fintype.card_pi]
  simp [format]

/-- Equal local dimensions, arbitrary positive order. -/
theorem lower (hd : 0 < d) (hn : 1 ≤ n) (hk : k * (d*(n-1)+1) < n^d) :
    ∃ Y : Arr ℕ (format d n), AllCuts (n^(d/2)) (m := format d n) (fun a => (Y a : ℂ)) ∧
      ¬ BorderRankLE (m := format d n) k (fun a => (Y a : ℂ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨Y, _, he⟩ := supported hd (S := Finset.univ (α := Fin d → Fin (n+1)))
    (k := k) (by simpa using hk)
  exact ⟨Y, allCuts (by omega) _, he⟩

/-- Odd orders have one extra free factor beyond the square of the cut cap. -/
theorem odd_lower {t : ℕ} (hn : 1 ≤ n)
    (hk : k * ((2*t+1)*(n-1)+1) < n * (n^t)^2) :
    ∃ Y : Arr ℕ (format (2*t+1) n),
      AllCuts (n^t) (m := format (2*t+1) n) (fun a => (Y a : ℂ)) ∧
      ¬ BorderRankLE (m := format (2*t+1) n) k (fun a => (Y a : ℂ)) := by
  have h : k * ((2*t+1)*(n-1)+1) < n^(2*t+1) := by
    rw [pow_succ', mul_comm 2 t, pow_mul, mul_comm t 2]
    exact hk
  simpa only [show (2*t+1)/2 = t by omega] using lower (by omega) hn h

theorem five_qubits :
    ∃ Y : Arr ℕ (format 5 2), AllCuts 4 (m := format 5 2) (fun a => (Y a : ℂ)) ∧
      ¬ BorderRankLE (m := format 5 2) 5 (fun a => (Y a : ℂ)) :=
  lower (d := 5) (n := 2) (by decide) (by decide) (by decide)

section Binary
variable {I J 𝕂 : Type} [Fintype J] [Field 𝕂]

/-- A row and column cover of the nonzero entries gives a rank bound. -/
theorem rank_cover (M : Matrix I J 𝕂) (U : Finset I) (V : Finset J)
    (h : ∀ i j, i ∉ U → j ∉ V → M i j = 0) :
    M.rank ≤ U.card + V.card := by
  classical
  let A : Matrix I (U ⊕ V) 𝕂 := Matrix.of fun i t => match t with
    | .inl u => if u.val = i then 1 else 0
    | .inr v => if i ∈ U then 0 else M i v.val
  let B : Matrix (U ⊕ V) J 𝕂 := Matrix.of fun t j => match t with
    | .inl u => M u.val j
    | .inr v => if v.val = j then 1 else 0
  have he : A * B = M := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    by_cases hi : i ∈ U
    · have hi' (u : U) : u.val = i ↔ u = ⟨i,hi⟩ := by rw [Subtype.ext_iff]
      simp [A, B, hi, hi']
    · have hh (u : U) : u.val ≠ i := fun hu => hi (hu ▸ u.property)
      by_cases hj : j ∈ V
      · have hj' (v : V) : v.val = j ↔ v = ⟨j,hj⟩ := by rw [Subtype.ext_iff]
        simp [A, B, hi, hh, hj']
      · have hj' (v : V) : v.val ≠ j := fun hv => hj (hv ▸ v.property)
        simp [A, B, hh, hj', h i j hi hj]
  rw [← he]
  exact (Matrix.rank_mul_le_left A B).trans
    (A.rank_le_card_width.trans (by simp))

variable [Fintype I]

def weight (a : I → Fin 2) : ℕ := ∑ i, if a i = 1 then 1 else 0

def ball (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) : Finset (I → Fin 2) :=
  Finset.univ.filter (fun a => weight a ≤ m)

variable [DecidableEq I]

theorem card_layer (j : ℕ) :
    (Finset.univ.filter (fun a : I → Fin 2 => weight a = j)).card =
      (Fintype.card I).choose j := by
  let F (a : I → Fin 2) := Finset.univ.filter (fun i => a i = 1)
  have hF (a) : (F a).card = weight a := by simp [weight, F, Finset.sum_boole]
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun a _ => F a) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hF a).trans
      (Finset.mem_filter.mp ha).2⟩
  · intro a _ b _ hab
    funext i
    have he : a i = 1 ↔ b i = 1 := by
      simpa [F] using Finset.ext_iff.mp hab i
    omega
  · intro S hS
    let a (i : I) : Fin 2 := if i ∈ S then 1 else 0
    have he : F a = S := by ext; simp [F,a]
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    rw [← hF, he]
    exact (Finset.mem_powersetCard.mp hS).2

theorem card_ball (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) :
    (ball I m).card = ∑ j ∈ Finset.range (m+1), (Fintype.card I).choose j := by
  let L (j : ℕ) := Finset.univ.filter (fun a : I → Fin 2 => weight a = j)
  have he : ball I m = (Finset.range (m+1)).biUnion L := by
    ext a
    simp [ball, L]
  have hd : ((Finset.range (m+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint L := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun a ha hb => hij
      ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  rw [he, Finset.card_biUnion hd]
  exact Finset.sum_congr rfl fun i _ => card_layer i

theorem cubic_cuts (Y : Arr 𝕂 (format d 2)) (h : ∀ a, a ∉ ball (Fin d) 3 → Y a = 0) :
    AllCuts (d+2) Y := by
  intro S
  refine (rank_cover (flat S Y) (ball S 1) (ball ↥Sᶜ 1) ?_).trans ?_
  · intro u v hu hv
    obtain ⟨a, ha⟩ := (split_equiv (format d 2) S).surjective (u, v)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
    refine (flat_apply_split S Y a).trans (h a ?_)
    have he : weight (split_equiv (format d 2) S a).1 +
        weight (split_equiv (format d 2) S a).2 = weight a := by
      let f (i) := if a i = 1 then 1 else 0
      exact (congrArg₂ (· + ·) (S.sum_coe_sort f) (Sᶜ.sum_coe_sort f)).trans
        (S.sum_add_sum_compl f)
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
    simp only [split_equiv, Equiv.coe_fn_mk] at he
    omega
  · simp only [card_ball, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
      Nat.choose_one_right, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    have := S.card_le_univ
    rw [Fintype.card_fin] at this
    omega

theorem card_cubic (d : ℕ) :
    6 * (ball (Fin d) 3).card = (d+1) * (d^2 + 6 - d) := by
  rw [card_ball, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right]
  have h₂ (d : ℕ) : 2 * d.choose 2 + d = d^2 := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith
  have h₃ (d : ℕ) : 6 * d.choose 3 + 3*d^2 = d^3 + 2*d := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [Nat.choose_succ_succ]
      nlinarith [h₂ d]
  rw [Nat.mul_sub]
  apply Nat.eq_sub_of_add_eq
  nlinarith [h₂ d, h₃ d]

theorem binary (hd : 0 < d) (hk : 6*k+d < d^2+6) :
    ∃ Y : Arr ℕ (format d 2), (∀ a, a ∉ ball (Fin d) 3 → Y a = 0) ∧
      AllCuts (d+2) (m := format d 2) (fun a => (Y a : ℂ)) ∧
      ¬ BorderRankLE (m := format d 2) k (fun a => (Y a : ℂ)) := by
  have hc : k * (d*1 + 1) < (ball (Fin d) 3).card := by
    apply Nat.lt_of_mul_lt_mul_left (a := 6)
    rw [card_cubic, mul_one, ← mul_assoc, mul_comm (6*k)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨Y, h, he⟩ := supported (n := 1) hd hc
  exact ⟨Y, h, cubic_cuts _ (fun a ha => by simp [h a ha]), he⟩

theorem quadratic (hr : 3 ≤ r) (hk : 6*k + 5*r < r^2 + 12) :
    ∃ Y : Arr ℕ (format (r-2) 2), AllCuts r (m := format (r-2) 2) (fun a => (Y a : ℂ)) ∧
      ¬ BorderRankLE (m := format (r-2) 2) k (fun a => (Y a : ℂ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ r)
  rw [add_comm 2 d, Nat.add_sub_cancel]
  obtain ⟨Y, _, h, he⟩ := binary (d := d) (k := k) (by omega) (by nlinarith)
  exact ⟨Y, h, he⟩

/-- Any uniform bound at any fixed local support cap at least two must pay
the binary obstruction. The order and all local dimensions may vary. -/
theorem universal_bound (hr : 3 ≤ r) (hn : 2 ≤ n)
    (cap : ∀ d : ℕ, 0 < d → ∀ (m : Fin d → ℕ) (Y : Arr ℂ m),
      AllCuts r Y → (∀ i, (flat {i} Y).rank ≤ n) → BorderRankLE k Y) :
    r^2 + 12 ≤ 6*k + 5*r := by
  by_contra! h
  obtain ⟨Y, hy, he⟩ := quadratic hr h
  exact he (cap (r-2) (by omega) (format (r-2) 2) _ hy
    (fun i => (singleton _ i).trans hn))

end Binary

/-- Exponents in the comparison table for Theorem 1 of He. -/
theorem he_exponents :
    let e (r : ℕ) := 2*r^2 + 2*r - 1
    (e 2, e 3, e 4, e 5) = (11, 23, 39, 59) := by decide

end FlatteningBorderRank.LocalLower
end
end
