module

public import FlatteningBorderRank.Assembly

/-! # A quantitative obstruction to real border rank

One real contraction kills one product. The squared norm of the functional
occurs on both sides of the induction estimate, so no compactness argument
or normalization choice is necessary.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox

abbrev format (d : ℕ) : Fin d → ℕ := fun _ => 2

def v (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

def T (d : ℕ) (c : ℂ) : Arr ℝ (format d) :=
  fun a => (c * ∏ j, v (a j)).re

variable {d : ℕ}

/-- Taking the real part of a complex rank-one tensor costs at most two
products after complexification. -/
theorem complex_rank (hd : 0 < d) (c : ℂ) :
    RankLE (m := format d) 2 (fun a => (T d c a : ℂ)) := by
  rw [← Fintype.card_fin 2]
  apply rank_of_weighted hd
    (fun i : Fin 2 => if i = 0 then c/2 else (starRingEnd ℂ) c/2)
    (fun i _ b => if i = 0 then v b else (starRingEnd ℂ) (v b))
  intro a
  let z := c * ∏ j, v (a j)
  have h : (z.re : ℂ) = z/2 + (starRingEnd ℂ) z/2 := by
    rw [← add_div, Complex.add_conj]
    push_cast
    ring
  simp only [T, Fin.sum_univ_two, ite_true, one_ne_zero, ite_false]
  simpa only [z, map_mul, map_prod, div_mul_eq_mul_div] using h

/-- All real flattenings have rank at most two. -/
theorem allCuts (d : ℕ) (c : ℂ) : AllCuts 2 (T d c) := by
  intro S
  let l (x : Coord (format d) S) : ℂ := c * ∏ i : S, v (x i)
  let r (y : Coord (format d) Sᶜ) : ℂ := ∏ i : ↥Sᶜ, v (y i)
  let A : Matrix _ (Fin 2) ℝ := Matrix.of fun x t => if t = 0 then (l x).re else -(l x).im
  let B : Matrix (Fin 2) _ ℝ := Matrix.of fun t y => if t = 0 then (r y).re else (r y).im
  have h : flat S (T d c) = A * B := by
    ext x y
    let a : FullIdx (format d) := fun i =>
      if h : i ∈ S then x ⟨i,h⟩ else y ⟨i, Finset.mem_compl.mpr h⟩
    have he : c * ∏ i, v (a i) = l x * r y := by
      rw [← S.prod_mul_prod_compl (fun i => v (a i)), ← mul_assoc]
      unfold l r
      rw [Finset.prod_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl),
        Finset.prod_subtype Sᶜ (p := fun i => i ∈ Sᶜ) (fun _ => Iff.rfl)]
      congr 2
      · exact Finset.prod_congr rfl fun i _ => by simp [a, i.property]
      · funext i
        simp [a, Finset.mem_compl.mp i.property]
    change (c * ∏ i, v (a i)).re = _
    rw [he, Complex.mul_re, Matrix.mul_apply, Fin.sum_univ_two]
    simp [A, B, sub_eq_add_neg]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (A.rank_le_card_width.trans_eq (Fintype.card_fin 2))

def contract (w : Fin 2 → ℝ) (Y : Arr ℝ (format (d+1))) : Arr ℝ (format d) :=
  fun a => ∑ i, w i * Y (Fin.cons (α := fun _ => Fin 2) i a)

def scalar (w : Fin 2 → ℝ) : ℂ := ⟨w 0, w 1⟩

theorem contract_T (w : Fin 2 → ℝ) (c : ℂ) :
    contract (d := d) w (T (d+1) c) = T d (scalar w * c) := by
  funext a
  rw [contract, Fin.sum_univ_two]
  unfold T
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  simp [v, scalar, Complex.mul_re, Complex.mul_im]
  ring

theorem sqF_head (Y : Arr ℝ (format (d+1))) :
    sqF Y = ∑ a : FullIdx (format d),
      ((Y (Fin.cons (α := fun _ => Fin 2) 0 a))^2 + (Y (Fin.cons (α := fun _ => Fin 2) 1 a))^2) := by
  let e := Fin.consEquiv (n := d) (fun _ => Fin 2)
  unfold sqF
  rw [← e.sum_comp (fun a => ‖Y a‖ ^ 2), Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.sum_add_distrib]
  simp only [e, Fin.consEquiv_apply, Real.norm_eq_abs, sq_abs]

theorem contract_bound (w : Fin 2 → ℝ) (Y : Arr ℝ (format (d+1))) :
    sqF (contract w Y) ≤ Complex.normSq (scalar w) * sqF Y := by
  rw [sqF_head Y, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let x := Y (Fin.cons (α := fun _ => Fin 2) 0 a)
  let y := Y (Fin.cons (α := fun _ => Fin 2) 1 a)
  rw [contract, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, scalar, Complex.normSq_mk]
  change (w 0 * x + w 1 * y)^2 ≤ (w 0 * w 0 + w 1 * w 1) * (x^2 + y^2)
  nlinarith only [sq_nonneg (w 1 * x - w 0 * y)]

theorem annihilator (x : Fin 2 → ℝ) :
    ∃ w : Fin 2 → ℝ, scalar w ≠ 0 ∧ ∑ i, w i * x i = 0 := by
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · exact ⟨fun _ => 1, by simp [scalar, Complex.ext_iff], by simp [Fin.sum_univ_two,h.1,h.2]⟩
  refine ⟨fun i => if i = 0 then x 1 else -x 0, ?_, ?_⟩
  · simp [scalar, Complex.ext_iff]
    tauto
  · simp [Fin.sum_univ_two, mul_comm]

theorem annihilating_contract (hd : 0 < d) {Y : Arr ℝ (format (d+1))}
    (hY : RankLE d Y) : ∃ w, scalar w ≠ 0 ∧ RankLE (d - 1) (contract w Y) := by
  obtain ⟨s,hs,v,h⟩ := hY
  cases s with
  | zero =>
    refine ⟨fun _ => 1, by simp [scalar,Complex.ext_iff], 0, Nat.zero_le _, fun i => Fin.elim0 i, ?_⟩
    intro a
    simp [contract,h]
  | succ s =>
    obtain ⟨w,hw,h0⟩ := annihilator (v 0 0)
    obtain ⟨k,hk,hv⟩ := rank_contract_head hd v h 0 w h0
    exact ⟨w, hw, k, by omega, hv⟩

theorem contract_sub (w : Fin 2 → ℝ) (Y Z : Arr ℝ (format (d+1))) :
    contract w (Y - Z) = contract w Y - contract w Z := by
  funext a
  simp only [contract, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- A quantitative obstruction, including arbitrary non-normalized coefficients. -/
theorem separation (hd : 0 < d) (c : ℂ) {Y : Arr ℝ (format d)}
    (hY : RankLE (d - 1) Y) : Complex.normSq c ≤ sqF (T d c - Y) := by
  cases d with
  | zero => omega
  | succ d =>
    induction d generalizing c with
    | zero =>
      obtain ⟨n, hn, v', h⟩ := hY
      obtain rfl : n = 0 := by omega
      rw [sqF_head, Complex.normSq_apply]
      simp [T, h, v, Complex.mul_re]
      nlinarith
    | succ d ih =>
      obtain ⟨w, hw, hW⟩ := annihilating_contract (d := d+1) (by omega) hY
      have h := ih (scalar w * c) (by omega) hW
      rw [Complex.normSq_mul, ← contract_T, ← contract_sub] at h
      exact (mul_le_mul_iff_right₀ (Complex.normSq_pos.mpr hw)).mp
        (h.trans (contract_bound _ _))

theorem not_border (hd : 0 < d) {c : ℂ} (hc : c ≠ 0) :
    ¬ BorderRankLE (d - 1) (T d c) := by
  intro h
  obtain ⟨_, hY, herr⟩ := h (Complex.normSq c) (Complex.normSq_pos.mpr hc)
  exact herr.not_ge (separation hd c hY)

end FlatteningBorderRank.RealExample
end
end
