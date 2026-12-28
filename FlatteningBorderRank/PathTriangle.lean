module

public import FlatteningBorderRank.PathPieces

/-! # The triangular case of the matrix expansion -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Finset

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)}
local notation "E" => Module.End K V

def Cross (s : Finset (Fin d)) (T : Choices m E) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ b c, Commute (T i b) (T j c)

def word {T : Choices m E} (hc : Cross s T) (a : FullIdx m) : E :=
  s.noncommProd (fun i => T i (a i)) (fun i hi j hj h => hc i hi j hj h _ _)

def group (s : Finset (Fin d)) (c : Choices m K) (N : Choices m E) (h : ℕ)
    (F : E → E) (a : FullIdx m) : E :=
  ∑ t ∈ powersetCard h s, ((∏ i ∈ s \ t, c i (a i)) * (h.factorial : K)⁻¹) •
    diff t (fun u => F (∑ i ∈ u, N i (a i)))

variable [CharZero K]

theorem Chains.pieces {h n : ℕ} {L : Submodule K (Module.End K V)} {F : E → E}
    (hf : Chains (L : Set E) h F n) (w : ℕ → ℕ) (c : Choices m K) (N : Choices m E)
    (hN : ∀ i ∈ s, ∀ b, N i b ∈ L) :
    Pieces (Packet w s) (group s c N h F) (n * w h) := by
  induction hf with
  | zero => rw [zero_mul]; exact Pieces.zero.congr fun a => by simp [group, diff]
  | atom x y b =>
    let B : Choices m (ℕ → K) := fun i v j => b j (N i v)
    rw [one_mul]
    refine (Pieces.atom ((h.factorial : K)⁻¹ • x) y
      (show Packet w s (coeffFn s c B h) (w h) from ⟨c,B,h,rfl,rfl⟩)).congr (fun a => ?_)
    rw [coeffFn, rays_coeff _ _ _ le_rfl, ite_eq_left rfl]
    simp only [group, diff, map_sum, B, Finset.sum_smul, Finset.smul_sum, Finset.mul_sum]
    ext v
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      smul_smul, ← Int.cast_smul_eq_zsmul K]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    simp [ mul_comm, mul_assoc, mul_left_comm]
  | add _ _ hi hj =>
    rw [add_mul]
    exact (hi.add hj).congr (fun a => by simp only [group, diff, smul_add, sum_add_distrib])
  | change _ he hn ih =>
    refine (ih.mono (Nat.mul_le_mul_right _ hn)).congr (fun a => ?_)
    refine sum_congr rfl fun t ht => ?_
    congr 1
    refine sum_congr rfl fun u hu => ?_
    dsimp only; rw [he (∑ i ∈ u, N i (a i)) (L.sum_mem fun i hi => hN i ((mem_powersetCard.mp ht).1 ((mem_powerset.mp hu) hi)) _)]

def polar {I : Type} (N : I → E) (t : Finset I) : E :=
  (t.card.factorial : K)⁻¹ • diff t (fun u => (∑ i ∈ u, N i)^t.card)

theorem polar_eq {I : Type} (N : I → E) (t : Finset I)
    (hc : (t : Set I).Pairwise (Function.onFun Commute N)) :
    polar N t = t.noncommProd N hc := by
  rw [polar, diff_power t N hc _ le_rfl, ite_eq_left rfl, ← Nat.cast_smul_eq_nsmul K]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) _

theorem word_powerset {T : Choices m E} (hc : Cross s T) (c : Choices m K) (N : Choices m E)
    (hN : Cross s N) (he : ∀ i ∈ s, ∀ b, T i b = c i b • (1 : E) + N i b)
    (a : FullIdx m) :
    word hc a = ∑ t ∈ s.powerset, (∏ i ∈ s \ t, c i (a i)) • polar (fun i => N i (a i)) t := by
  induction s using Finset.induction_on with
  | empty => simp [word, polar, diff, sign]; erw [noncommProd_empty]
  | @insert i s hi ih =>
    have hc' : Cross s T := fun j hj k hk => hc j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have hn' : Cross s N := fun j hj k hk => hN j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have e : word hc a = T i (a i) * word hc' a := noncommProd_insert_of_notMem _ _ _ _ hi
    rw [e, he i (mem_insert_self _ _), ih hc' hn' (fun j hj => he j (mem_insert_of_mem hj)),
      add_mul, smul_mul_assoc, one_mul, Finset.smul_sum, mul_sum, sum_powerset_insert hi]
    congr 1
    · refine sum_congr rfl fun t ht => ?_
      rw [insert_sdiff_of_notMem _ (notMem_mono (mem_powerset.mp ht) hi),
        prod_insert (show i ∉ s \ t from fun h => hi (mem_sdiff.mp h).1), smul_smul]
    · refine sum_congr rfl fun t ht => ?_
      have h := mem_powerset.mp ht
      have hI := insert_subset_insert i h
      have hp : (↑(insert i t) : Set (Fin d)).Pairwise
          (Function.onFun Commute (fun j => N j (a j))) :=
        fun j hj k hk hjk => hN j (hI hj) k (hI hk) hjk _ _
      rw [insert_sdiff_insert, sdiff_insert, erase_eq_of_notMem
        (show i ∉ s \ t from fun hh => hi (mem_sdiff.mp hh).1),
        polar_eq _ _ hp, noncommProd_insert_of_notMem _ _ _ _ (notMem_mono h hi),
        polar_eq _ _ (fun j hj k hk hjk => hn' j (h hj) k (h hk) hjk _ _), mul_smul_comm]

def total (w : ℕ → ℕ) (q : ℕ) : ℕ :=
  ∑ h ∈ range q, q.choose (h+1) * w h

theorem triangular [FiniteDimensional K V] {T : Choices m E} (hc : Cross s T)
    (c : Choices m K) (N : Choices m E) (hN : Cross s N)
    (he : ∀ i ∈ s, ∀ b, T i b = c i b • (1 : E) + N i b)
    (L : Submodule K E) (hl : Lowers (L : Set E)) (hm : ∀ i ∈ s, ∀ b, N i b ∈ L)
    (w : ℕ → ℕ) : Pieces (Packet w s) (word hc) (total w (finrank K V)) := by
  let q := finrank K V
  let A := fun h => group s c N h (fun x => x^h)
  have hp := Pieces.sum (range (s.card+1)) A (fun h => q.choose (h+1) * w h)
    (fun h _ => (hl.chains h).pieces w c N hm)
  have hcost : ∑ h ∈ range (s.card+1), q.choose (h+1) * w h ≤ total w q := by
    unfold total
    rcases le_total (s.card+1) q with h | h
    · exact sum_le_sum_of_subset (range_mono h)
    · exact (sum_subset (range_mono h) (fun j _ hj => by
        rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega), zero_mul])).symm.le
  refine (hp.mono hcost).congr (fun a => ?_)
  rw [word_powerset hc c N hN he a, sum_powerset]
  refine sum_congr rfl fun h _ => sum_congr rfl fun t ht => ?_
  rw [polar, (mem_powersetCard.mp ht).2, smul_smul]

end FlatteningBorderRank.Paths
