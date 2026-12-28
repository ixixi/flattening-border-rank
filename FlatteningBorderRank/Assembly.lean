module

public import FlatteningBorderRank.Basic

/-! # Assembling a separated expansion while keeping one axis of K free -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

theorem rank_of_separated {d r : ℕ} {m : Fin d → ℕ} {𝕂 I : Type} [Field 𝕂] [Fintype I]
    {X : Arr 𝕂 m} (K : Finset (Fin d)) (hK : K.Nonempty) (hm : ∀ i, m i ≤ r)
    (w : Coord m K → I → 𝕂) (v : I → (i : Fin d) → Fin (m i) → 𝕂)
    (hx : ∀ a : FullIdx m, X a = ∑ t, w (fun i => a i.val) t * ∏ i ∈ Kᶜ, v t i (a i)) :
    RankLE (r ^ (K.card - 1) * Fintype.card I) X := by
  classical
  obtain ⟨j, hj⟩ := hK
  let S := K.erase j
  let join (y : Coord m S) (b : Fin (m j)) : Coord m K := fun i =>
    if h : i.val = j then Fin.cast (congrArg m h.symm) b
    else y ⟨i.val, Finset.mem_erase.mpr ⟨h, i.property⟩⟩
  let f (z : I × Coord m S) (i : Fin d) (b : Fin (m i)) : 𝕂 :=
    if hi : i ∈ S then if b = z.2 ⟨i, hi⟩ then 1 else 0
    else if h : i = j then w (join z.2 (Fin.cast (congrArg m h) b)) z.1
    else v z.1 i b
  let e := (Fintype.equivFin (I × Coord m S)).symm
  refine ⟨_, ?_, fun t => f (e t), fun a => ?_⟩
  · rw [Fintype.card_prod, Nat.mul_comm]
    apply Nat.mul_le_mul_right
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _i : S, r := Finset.prod_le_prod (fun i _ => (Fintype.card_fin _).trans_le (hm _))
      _ = _ := by simp [S, Finset.card_erase_of_mem hj]
  · rw [hx, e.sum_comp (fun z => ∏ i : Fin d, f z i (a i)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    let y : Coord m S := fun i => a i.val
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
    · have he : join y (a j) = (fun i : K => a i.val) := by
        funext i
        obtain ⟨i, hi⟩ := i
        by_cases h : i = j
        · subst i
          simp [join]
        · simp [join, h, y]
      rw [← K.prod_mul_prod_compl (fun i => f (t, y) i (a i)),
        ← K.mul_prod_erase _ hj]
      have hs : (∏ i ∈ S, f (t, y) i (a i)) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [f, hi, y]
      have hf : f (t, y) j (a j) = w (fun i => a i.val) t := by
        simp only [f, show j ∉ S from Finset.notMem_erase _ _, dite_false, dite_true]
        simp [he]
      rw [hf, hs, mul_one]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hn := Finset.mem_compl.mp hi
      have hij : i ≠ j := fun e => hn (e.symm ▸ hj)
      simp [f, S, hn, hij]
    · intro z _ hz
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      apply Finset.prod_eq_zero (Finset.mem_univ i.val)
      exact dite_eq_left i.property |>.trans (ite_eq_right (Ne.symm hi))

/-- A scalar prefactor can be absorbed on any one axis. -/
theorem rank_of_weighted {𝕂 I : Type} [Field 𝕂] [Fintype I] {d : ℕ} {m : Fin d → ℕ}
    (hd : 0 < d) {X : Arr 𝕂 m} (c : I → 𝕂) (v : I → (i : Fin d) → Fin (m i) → 𝕂)
    (h : ∀ a, X a = ∑ t, c t * ∏ i, v t i (a i)) : RankLE (Fintype.card I) X := by
  let j : Fin d := ⟨0, hd⟩
  let e := (Fintype.equivFin I).symm
  refine ⟨_, le_rfl, fun t i b => (if i = j then c (e t) else 1) * v (e t) i b, fun a => ?_⟩
  rw [h, ← e.sum_comp (fun t => c t * ∏ i, v t i (a i))]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- Contracting the first axis of a binary tensor against a functional that
kills a chosen product leaves at most one fewer product. -/
theorem rank_contract_head {𝕂 : Type} [Field 𝕂] {d s : ℕ} (hd : 0 < d)
    {X : Arr 𝕂 (fun _ : Fin (d+1) => 2)} (v : Fin s → Fin (d+1) → Fin 2 → 𝕂)
    (h : ∀ a : Fin (d+1) → Fin 2, X a = ∑ t, ∏ i, v t i (a i))
    (k : Fin s) (w : Fin 2 → 𝕂) (h0 : ∑ i, w i * v k 0 i = 0) :
    RankLE (s - 1) (m := fun _ : Fin d => 2)
      (fun a : Fin d → Fin 2 => ∑ i, w i * X (Fin.cons (α := fun _ => Fin 2) i a)) := by
  let S := Finset.univ.erase k
  have hS : Fintype.card S = s - 1 := by simp [S]
  rw [← hS]
  apply rank_of_weighted hd (fun t : S => ∑ i, w i * v t.val 0 i)
    (fun t j => v t.val j.succ)
  intro a
  rw [S.sum_coe_sort (fun t => (∑ i, w i * v t 0 i) * ∏ j, v t j.succ (a j))]
  unfold S
  rw [Finset.sum_erase _ (by rw [h0, zero_mul])]
  simp only [h, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

end FlatteningBorderRank
end
end
