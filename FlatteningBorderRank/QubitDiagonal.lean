module

public import FlatteningBorderRank.WExample
public import FlatteningBorderRank.LocalLower

/-! # Diagonals across a balanced cut of qubits -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.LocalLower
open SimApprox Finset

variable {d r : ℕ} {m : Fin d → ℕ}

def diagonal (u : Fin r → FullIdx m) (a : FullIdx m) : ℝ :=
  ∑ j, if a = u j then 1 else 0

theorem diagonal_rank {K : Type} [Field K] (u : Fin r → FullIdx m) :
    RankLE r (m := m) (fun a => ∑ j : Fin r, if a = u j then (1 : K) else 0) := by
  refine ⟨r,le_rfl,fun j i x => if x = u j i then 1 else 0,fun a => ?_⟩
  refine sum_congr rfl fun j _ => ?_
  by_cases h : a = u j
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem qubit_diagonal {t : ℕ} (hr : r ≤ 2^t) :
    ∃ X : Arr ℝ (format (2*t) 2), AllCuts r X ∧ RankLE r X ∧
      ∀ k, BorderRankLE (m := format (2*t) 2) k (fun a => (X a : ℂ)) ↔ r ≤ k := by
  classical
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin (2*t))).card by simp; omega)
  have ht : Sᶜ.card = t := by rw [card_compl,Fintype.card_fin,hs]; omega
  have hc (P : Finset (Fin (2*t))) (hp : P.card = t) :
      Fintype.card (Fin r) ≤ Fintype.card (P → Fin 2) := by simpa [Fintype.card_fun,hp] using hr
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (hc S hs)
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le (hc _ ht)
  let e := split_equiv (format (2*t) 2) S
  let w := fun j => e.symm (u j,v j)
  let Y : Arr ℂ (format (2*t) 2) := fun a => (diagonal w a : ℂ)
  have hy : RankLE r Y := by simpa [Y,diagonal] using diagonal_rank (K := ℂ) w
  have hm : (flat S Y).submatrix u v = 1 := by
    ext i j
    let a := e.symm (u i,v j)
    have ha : e a = (u i,v j) := e.apply_symm_apply _
    have he := flat_apply_split S Y a
    change flat S Y (e a).1 (e a).2 = _ at he
    rw [ha] at he
    change flat S Y (u i) (v j) = _
    rw [he,Matrix.one_apply]
    have heq (l : Fin r) : a = w l ↔ i = l ∧ j = l := by
      rw [← e.injective.eq_iff,ha,show e (w l) = (u l,v l) from e.apply_symm_apply _,
        Prod.mk.injEq,u.injective.eq_iff,v.injective.eq_iff]
    simp only [Y,diagonal,heq]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · by_cases h : i = j <;> simp [h,eq_comm]
    · intro l _ h
      simp [Ne.symm h]
  have hX : RankLE r (diagonal w) := diagonal_rank w
  refine ⟨_,hX.allCuts,hX,fun k => ⟨fun hk => ?_,fun hk => (hy.mono hk).border⟩⟩
  have hsub := Matrix.rank_submatrix_le (flat S Y) u v
  rw [hm,Matrix.rank_one,Fintype.card_fin] at hsub
  exact hsub.trans (hk.allCuts S)

theorem diagonal_universal {k : ℕ} (r : ℕ)
    (h : ∀ d, 0 < d → ∀ X : Arr ℝ (format d 2), AllCuts r X →
      BorderRankLE (m := format d 2) k (fun a => (X a : ℂ))) : r ≤ k := by
  by_cases hr : 0 < r
  · obtain ⟨X,hX,_,he⟩ := qubit_diagonal (r := r) (t := r) Nat.lt_two_pow_self.le
    exact (he k).mp (h _ (by omega) X hX)
  omega

end FlatteningBorderRank.LocalLower
