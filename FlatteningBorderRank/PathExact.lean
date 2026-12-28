module

public import FlatteningBorderRank.PathMatrix
public import FlatteningBorderRank.Interpolation.Lifting

/-! # Exact interpolation at ordinary and conjugate nodes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Finset Polynomial

variable {K k V : Type} [Field K] [Field k] [AddCommGroup V] [Module K V]
    {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)}
    {F : FullIdx m → Module.End K V} {n : ℕ}

def Via (φ : k →+* K) : Prices m K := fun s f n =>
  ∃ c : Choices m k, f = (fun a => φ (∏ j ∈ s, c j (a j))) ∧ n = 1

def Samples (φ : k →+* K) (s : Finset (Fin d)) (f : Arr K m) (n : ℕ) : Prop :=
  ∃ (u : Fin n → K) (g : Fin n → Choices m k), ∀ a,
    f a = ∑ j : Fin n, u j * φ (∏ i ∈ s, g j i (a i))

theorem Samples.pieces {φ : k →+* K} {f : Arr K m} (h : Samples φ s f n)
    (z : ℤ) (x : V) (y : Dual K V) :
    Pieces (Via φ s) (fun a => (z • f a) • y.smulRight x) n := by
  obtain ⟨u,g,he⟩ := h
  have hs := Pieces.sum_const (Finset.univ : Finset (Fin n))
    (fun j a => φ (∏ i ∈ s, g j i (a i)) • y.smulRight ((z • u j) • x))
    (fun j _ => Pieces.atom ((z • u j) • x) y
      (show Via φ s (fun a => φ (∏ i ∈ s, g j i (a i))) 1 from ⟨g j,rfl,rfl⟩))
  rw [card_univ,Fintype.card_fin,mul_one] at hs
  refine hs.congr fun a => ?_
  rw [he a, Finset.smul_sum, Finset.sum_smul]
  refine sum_congr rfl fun j _ => ?_
  ext v
  simp [smul_smul, mul_comm, mul_assoc, mul_left_comm]

def direction (s : Finset (Fin d)) (c : Choices m K) (b : Choices m (ℕ → K))
    (h : ℕ) (B : Finset ℕ) : Arr K m := fun a =>
  (affine s (fun i => c i (a i)) (fun i => ∑ j ∈ B, b i (a i) j)).coeff h

theorem direction_exact [CharZero K] (s : Finset (Fin d)) (c : Choices m K)
    (b : Choices m (ℕ → K)) (h : ℕ) (B : Finset ℕ) :
    Samples (RingHom.id K) s (direction s c b h B) (s.card+1) := by
  let v (j : Fin (s.card+1)) : K := j.val
  have hi : Set.InjOn v ↑(Finset.univ : Finset (Fin (s.card+1))) :=
    (show Function.Injective v from fun _ _ h => Fin.ext (Nat.cast_injective h)).injOn
  refine ⟨fun j => (Lagrange.basis univ v j).coeff h,
    fun j i x => (∑ l ∈ B, b i x l) * v j + c i x, fun a => ?_⟩
  let p := affine s (fun i => c i (a i)) (fun i => ∑ j ∈ B, b i (a i) j)
  have hd : p.natDegree ≤ s.card := by
    apply (natDegree_prod_le _ _).trans
    refine le_trans ( Finset.sum_le_card_nsmul s (fun i =>
        (C (∑ j ∈ B, b i (a i) j) * X + C (c i (a i))).natDegree) 1 (fun _ _ =>
      natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))) ?_
    simp
  have hdeg : p.degree < ↑(Finset.univ : Finset (Fin (s.card+1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
  have he := congrArg (fun f : K[X] => f.coeff h) (Lagrange.eq_interpolate (f := p) hi hdeg)
  simpa only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, p, direction,
    affine, eval_prod, eval_mul, eval_C, eval_add, eval_X, RingHom.id_apply, mul_comm] using he

theorem direction_real (s : Finset (Fin d)) (c : Choices m ℂ)
    (b : Choices m (ℕ → ℂ)) (h : ℕ) (B : Finset ℕ) :
    Samples Complex.ofRealHom s (direction s c b h B) (s.card * (2*h+1)+1) := by
  have he : 2*(h+1)-1 = 2*h+1 := by omega
  obtain ⟨R⟩ := (show Nonempty (LiftRule Complex.ofRealHom (h+1) (2*h+1)) from
    he ▸ realRule_exists (h+1))
  refine ⟨fun j => (shiftedBasis R.node j).coeff h, fun j i x =>
    R.atPoint (c i x) (∑ l ∈ B, b i x l) j.val, fun a => ?_⟩
  simpa only [direction,affine,add_comm] using R.extract s (fun i => c i (a i))
    (fun i => ∑ l ∈ B, b i (a i) l) (Nat.lt_succ_self h)

theorem coeffFn_directions (s : Finset (Fin d)) (c : Choices m K)
    (b : Choices m (ℕ → K)) (h : ℕ) (a : FullIdx m) :
    coeffFn s c b h a =
      ∑ B ∈ (range h).powerset, sign (range h) B • direction s c b h B a := by
  simp only [coeffFn, rays, diff, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, direction]

theorem Pieces.exact [CharZero K] (hf : Pieces (Packet (fun h => 2^h) s) F n) :
    Pieces (Product s) F ((s.card+1)*n) := by
  induction hf with
  | zero => rw [mul_zero]; exact .zero
  | atom x y hp =>
    obtain ⟨c,b,h,rfl,rfl⟩ := hp
    have hsum := Pieces.sum_const (range h).powerset (fun B a =>
      (sign (range h) B • direction s c b h B a) • y.smulRight x)
      (fun B _ => (direction_exact s c b h B).pieces (sign (range h) B) x y)
    rw [card_powerset,card_range,mul_comm] at hsum
    exact hsum.congr fun a => by rw [coeffFn_directions, Finset.sum_smul]
  | add _ _ ha hb => rw [mul_add]; exact ha.add hb
  | mono _ hn ih => exact ih.mono (Nat.mul_le_mul_left _ hn)

def exactDirections (h : ℕ) : Finset (Finset ℕ) :=
  if h = 0 then (range h).powerset else (range h).powerset.erase ∅

theorem coeffFn_exact (s : Finset (Fin d)) (c : Choices m K)
    (b : Choices m (ℕ → K)) (h : ℕ) (a : FullIdx m) :
    coeffFn s c b h a =
      ∑ B ∈ exactDirections h, sign (range h) B • direction s c b h B a := by
  rw [coeffFn_directions,exactDirections]
  split
  · rfl
  · rename_i hn
    symm
    apply sum_subset (erase_subset _ _)
    intro t ht ht'
    have : t = ∅ := by by_contra h; exact ht' (mem_erase.mpr ⟨h,ht⟩)
    subst t
    simp [direction, affine, ← map_prod, coeff_C, hn]

theorem Pieces.real_samples {U : Type} [AddCommGroup U] [Module ℂ U]
    {G : FullIdx m → Module.End ℂ U} (hf : Pieces (Packet liftPrice s) G n) :
    Pieces (Via Complex.ofRealHom s) G ((s.card+1)*n) := by
  induction hf with
  | zero => rw [mul_zero]; exact .zero
  | atom x y hp =>
    obtain ⟨c,b,h,rfl,rfl⟩ := hp
    have hs := Pieces.sum_const (exactDirections h) (fun B a =>
      (sign (range h) B • direction s c b h B a) • y.smulRight x)
      (fun B _ => (direction_real s c b h B).pieces (sign (range h) B) x y)
    have he : liftPrice h = (exactDirections h).card * (2*h+1) := by
      unfold liftPrice exactDirections
      split <;> simp [card_erase_of_mem]
    refine (hs.congr (G := fun a => coeffFn s c b h a • y.smulRight x) ?_).mono ?_
    · exact fun a => by rw [coeffFn_exact, Finset.sum_smul]
    · rw [he, mul_left_comm (s.card+1)]
      exact Nat.mul_le_mul_left _ (by nlinarith)
  | add _ _ ha hb => rw [mul_add]; exact ha.add hb
  | mono _ hn ih => exact ih.mono (Nat.mul_le_mul_left _ hn)

end FlatteningBorderRank.Paths
