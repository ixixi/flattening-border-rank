module

public import FlatteningBorderRank.Algebra.RealSupport
public import FlatteningBorderRank.Algebra.RealTruncation
public import SimApprox.Endpoints

/-! # Classification and uniqueness of nearest tensors -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox

variable {d k : ℕ} {c : ℂ}

/-- Orthogonal projection onto the words of weight less than k. -/
theorem trunc_split {u : Fin d → ℂ} (hu : ∀ i, ‖u i‖ = 1) (c : ℂ)
    {Y : Arr ℝ (format d)} (hy : ∀ a, k ≤ weight a → rot u Y a = 0) :
    sqF (T d c - Y) = sqF (T d c - trunc u c k) + sqF (Y - trunc u c k) := by
  rw [← rot_sqF hu, ← rot_sqF hu (T d c - trunc u c k), ← rot_sqF hu (Y - trunc u c k)]
  simp only [rot_sub, rot_trunc hu, sqF, Pi.sub_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : weight a < k
  · simp [ha, norm_sub_rev (rot u Y a) (rot u (T d c) a)]
  · simp [ha, hy a (le_of_not_gt ha)]

/-- Oriented unit representatives of the lines of a minimizer. -/
def admissible (c : ℂ) (k : ℕ) (u : Fin d → Circle) : Prop :=
  (c * (∏ i, (u i : ℂ)) * Complex.I ^ k).re = 0

theorem nearest_iff (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d) (Y : Arr ℝ (format d)) :
    Nearest c k Y ↔ ∃ u : Fin d → Circle,
      admissible c k u ∧ Y = trunc (fun i => u i) c k := by
  have hd : 0 < d := by omega
  constructor
  · intro h
    obtain ⟨u, hs⟩ := h.support hc hk hkd
    have hu := fun i => Circle.norm_coe (u i)
    have he := trunc_split hu c hs
    rw [h.2, trunc_error hd hu c hk] at he
    have hb : (0 : ℝ) < ↑((d-1).choose (k-1)) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hn := sqF_nonneg (Y - trunc (fun i => u i) c k)
    have hq := mul_nonneg hb.le (sq_nonneg (c * (∏ i, (u i : ℂ)) * Complex.I ^ k).re)
    refine ⟨u, ?_, sub_eq_zero.mp ((sqF_eq_zero _).mp ?_)⟩
    · by_contra ha
      have hpos := mul_pos hb (sq_pos_of_ne_zero (show
        (c * (∏ i, (u i : ℂ)) * Complex.I ^ k).re ≠ 0 from ha))
      linarith only [he, hn, hpos]
    · linarith only [he, hn, hq]
  · rintro ⟨u, hu, rfl⟩
    have hun := fun i => Circle.norm_coe (u i)
    refine ⟨border_trunc hd hun c k, ?_⟩
    unfold admissible at hu
    rw [trunc_error hd hun c hk, hu]
    simp

theorem reorder_rot (p : Equiv.Perm (Fin d)) (u : Fin d → ℂ) (Y : Arr ℝ (format d)) :
    reorder p (rot u Y) = rot (fun i => u (p i)) (reorder p Y) := by
  funext a
  let e := p.arrowCongr (Equiv.refl (Fin 2))
  rw [reorder, rot, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  change Y (fun i => b (p.symm i)) *
    (∏ i, frame (u i) (a (p.symm i)) (b (p.symm i))) = _
  rw [← Equiv.prod_comp p (fun i => frame (u i) (a (p.symm i)) (b (p.symm i)))]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Equiv.symm_apply_apply]

theorem reorder_trunc (p : Equiv.Perm (Fin d)) (u : Fin d → ℂ) (c : ℂ) (k : ℕ) :
    reorder p (trunc u c k) = trunc (fun i => u (p i)) c k := by
  rw [trunc, reorder_rot, trunc]
  congr 1
  funext a
  have h : weight (fun i => a (p.symm i)) = weight a :=
    Equiv.sum_comp p.symm (fun i => (a i).val)
  have ht := congrFun (reorder_rot p u (T d c)) a
  rw [reorder_T, reorder] at ht
  simp only [reorder, h, ht]

theorem rot_contract (u : Fin (d+1) → Circle) (Y : Arr ℝ (format (d+1)))
    (a : FullIdx (format d)) :
    rot (fun i : Fin d => u i.succ) (contract (perp (dir (u 0))) Y) a =
      rot (fun i => u i) Y (Fin.cons (α := fun _ => Fin 2) 1 a) := by
  let e := Fin.consEquiv (n := d) (fun _ => Fin 2)
  rw [rot, rot, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [contract, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Fin.prod_univ_succ]
  have hw : frame (u 0) 1 b = perp (dir (u 0)) b := by simp [frame, perp, dir]
  simp only [e, Fin.consEquiv_apply, Fin.cons_succ, Fin.cons_zero, hw]
  ring

/-- Removing a perpendicular index reduces the truncation level by one. -/
theorem contract_trunc (u : Fin (d+1) → Circle) (c : ℂ) (k : ℕ) :
    contract (perp (dir (u 0))) (trunc (fun i => u i) c (k+1)) =
      trunc (fun i : Fin d => u i.succ) (scalar (perp (dir (u 0))) * c) k := by
  have ht := fun i : Fin d => Circle.norm_coe (u i.succ)
  apply rot_inj ht
  funext a
  rw [rot_trunc ht, rot_contract, rot_trunc (fun i => Circle.norm_coe (u i))]
  simp only [weight_cons, Fin.val_one, Nat.one_add, Nat.succ_lt_succ_iff]
  rw [← contract_T, rot_contract]

theorem trunc_kills (hd : 0 < d) (u : Fin (d+1) → Circle) (c : ℂ) (k : ℕ)
    (p : Equiv.Perm (Fin (d+1))) :
    BorderRankLE k (contract (perp (dir (u (p 0))))
      (reorder p (trunc (fun i => u i) c (k+1)))) := by
  rw [reorder_trunc, contract_trunc (fun i => u (p i))]
  exact border_trunc hd (fun i => Circle.norm_coe (u (p i.succ))) _ k

/-- For a minimizing truncation the lines are unique, without an orientation choice. -/
theorem trunc_eq_iff (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d)
    {u t : Fin d → Circle} (ha : admissible c k u) :
    trunc (fun i => u i) c k = trunc (fun i => t i) c k ↔
      ∀ i, (u i : ℂ)^2 = (t i : ℂ)^2 := by
  refine ⟨?_, fun h => trunc_sign h (fun i => Circle.norm_coe (t i)) c k⟩
  cases d with
  | zero => omega
  | succ d =>
    cases k with
    | zero => omega
    | succ k =>
      intro he i
      let p := Equiv.swap (0 : Fin (d+1)) i
      have hn := (nearest_iff hc hk hkd _).mpr ⟨u,ha,rfl⟩
      have h1 := trunc_kills (by omega) u c k p
      have h2 := trunc_kills (by omega) t c k p
      rw [← he] at h2
      simpa only [p, Equiv.swap_apply_left] using
        (hn.reorder p).unique hc (by omega) h1 h2

def Symmetric (Y : Arr ℝ (format d)) : Prop := ∀ p : Equiv.Perm (Fin d), reorder p Y = Y

theorem symmetric_iff (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d)
    {u : Fin d → Circle} (ha : admissible c k u) :
    Symmetric (trunc (fun i => u i) c k) ↔ ∀ i j, (u i : ℂ)^2 = (u j : ℂ)^2 := by
  constructor
  · intro h i j
    have he := (h (Equiv.swap i j)).symm
    rw [reorder_trunc] at he
    simpa only [Equiv.swap_apply_left] using
      (trunc_eq_iff hc hk hkd (t := fun t => u (Equiv.swap i j t)) ha).mp he i
  · intro h p
    rw [reorder_trunc]
    exact trunc_sign (fun i => h (p i) i) (fun i => Circle.norm_coe (u i)) c k

end FlatteningBorderRank.RealExample
end
end
