module

public import FlatteningBorderRank.PathLimit
public import FlatteningBorderRank.Refinement

/-! # Two independent boundary functions -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Finset Filter Topology

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d l n r : ℕ} {m : Fin d → ℕ} {P Q s : Finset (Fin d)}

theorem rank_product (hd : 0 < d) {X Y : Arr K m} (hx : RankLE n X) (hy : RankLE r Y) :
    RankLE (n*r) (fun a => X a * Y a) := by
  obtain ⟨a,ha,u,hu⟩ := hx
  obtain ⟨b,hb,v,hv⟩ := hy
  have he : Fintype.card (Fin a × Fin b) ≤ n*r := by
    simpa using Nat.mul_le_mul ha hb
  refine RankLE.mono ?_ he
  apply rank_of_weighted hd (fun _ => 1) (fun t i z => u t.1 i z * v t.2 i z)
  intro z
  rw [hu,hv,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,one_mul,Finset.prod_mul_distrib]

theorem rank_one_end (hP : P.Nonempty) (hm : ∀ i, m i ≤ l) (hs : s ⊆ Pᶜ)
    (f : Coord m P → K) (c : Choices m K) :
    RankLE (l^(P.card-1)) (fun a => f (fun i => a i.val) * ∏ i ∈ s, c i (a i)) := by
  have hx := rank_of_separated (m := m) (X := fun a => f (fun i => a i.val) *
    ∏ i ∈ s, c i (a i)) P hP hm (fun u (_ : Unit) => f u)
    (fun _ i b => if i ∈ s then c i b else 1)
  suffices ∀ a : FullIdx m, (∏ i ∈ s, c i (a i)) =
      ∏ i ∈ Pᶜ, if i ∈ s then c i (a i) else 1 from by
    simpa using hx (fun a => by simpa using congrArg (f (fun i => a i.val) * ·) (this a))
  intro a
  exact (prod_congr (s₁ := s) rfl (fun i hi => (ite_eq_left hi).symm)).trans
    (prod_subset hs (fun j _ hj => ite_eq_right hj))

def read (L : Coord m P → Dual K V) (R : Coord m Q → V)
    (F : FullIdx m → Module.End K V) : Arr K m :=
  fun a => L (fun i => a i.val) (F a (R (fun i => a i.val)))

theorem Pieces.rank {F : FullIdx m → Module.End K V} (hf : Pieces (Product s) F n)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hm : ∀ i, m i ≤ l) (hs : s ⊆ Pᶜ)
    (L : Coord m P → Dual K V) (R : Coord m Q → V) :
    RankLE (l^(P.card+Q.card-2)*n) (read L R F) := by
  induction hf with
  | zero => exact ⟨0,Nat.zero_le _,fun i => Fin.elim0 i,by simp [read]⟩
  | atom x y hp =>
    obtain ⟨c,rfl,rfl⟩ := hp
    have hd : 0 < d := by obtain ⟨i,_⟩ := hP; exact i.pos
    have hx := rank_one_end hP hm hs (fun p => L p x) c
    have hy : RankLE (l^(Q.card-1)) (fun a => y (R (fun i => a i.val))) := by
      simpa using rank_one_end hQ hm (empty_subset _) (fun q => y (R q)) (fun _ _ => 1)
    have h := rank_product hd hx hy
    rw [← pow_add,show P.card-1+(Q.card-1) = P.card+Q.card-2 by
      have := card_pos.mpr hP; have := card_pos.mpr hQ; omega] at h
    rw [mul_one]
    refine show RankLE _ _ from ?_
    convert h using 1
    funext a
    simp [read, mul_comm,mul_assoc]
  | add _ _ ha hb =>
    rw [mul_add]
    convert ha.add hb using 1
    funext a
    simp [read]
  | mono _ hn ih => exact ih.mono (Nat.mul_le_mul_left _ hn)

theorem Pieces.border {U : Type} [AddCommGroup U] [Module ℂ U]
    {F : FullIdx m → Module.End ℂ U} (hf : Pieces (Packet (fun h => 2^h) s) F n)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hm : ∀ i, m i ≤ l) (hs : s ⊆ Pᶜ)
    (L : Coord m P → Dual ℂ U) (R : Coord m Q → U) :
    BorderRankLE (l^(P.card+Q.card-2)*n) (read L R F) := by
  obtain ⟨G,hg,he⟩ := hf.limit
  have ht : Tendsto (fun z => sqF (read L R F - read L R (G z))) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h := tendsto_finsetSum univ fun a : FullIdx m => fun _ =>
      ((tendsto_const_nhds (x := read L R F a)).sub
        (he a (R (fun i => a i.val)) (L (fun i => a i.val)))).norm.pow 2
    simpa [sqF,read] using h
  intro ε hε
  obtain ⟨z,hz⟩ := (ht.eventually_lt_const hε).exists
  exact ⟨_,(hg z).rank hP hQ hm hs L R,hz⟩

end FlatteningBorderRank.Paths
