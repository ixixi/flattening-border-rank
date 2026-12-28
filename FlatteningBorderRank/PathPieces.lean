module

public import FlatteningBorderRank.PathChains

/-! # Accounting for rank-one operator coefficients -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Finset

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)} {i : Fin d}
local notation "E" => Module.End K V

abbrev Prices (m : Fin d → ℕ) (K : Type) := Finset (Fin d) → Arr K m → ℕ → Prop

def Packet (w : ℕ → ℕ) : Prices m K := fun s f n =>
  ∃ (c : Choices m K) (b : Choices m (ℕ → K)) (h : ℕ), f = coeffFn s c b h ∧ n = w h

def Product : Prices m K := fun s f n =>
  ∃ c : Choices m K, f = (fun a => ∏ j ∈ s, c j (a j)) ∧ n = 1

def Appendable (p : Prices m K) : Prop :=
  ∀ {s : Finset (Fin d)} {i : Fin d}, i ∉ s → ∀ {f n}, p s f n →
    ∀ g : Fin (m i) → K, p (insert i s) (fun a => g (a i) * f a) n

theorem packet_append (w : ℕ → ℕ) : Appendable (Packet (m := m) (K := K) w) := by
  rintro s i hi _ _ ⟨c,b,h,rfl,rfl⟩ g
  exact ⟨_,_,h,funext fun a => (coeffFn_insert hi c b h g a).symm,rfl⟩

theorem product_append : Appendable (Product (m := m) (K := K)) := by
  rintro s i hi _ _ ⟨c,rfl,rfl⟩ g
  refine ⟨Function.update c i g,funext fun a => ?_,rfl⟩
  rw [prod_insert hi, Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

/-- A sum of scalar functions with rank-one coefficients. -/
inductive Pieces (p : Arr K m → ℕ → Prop) : (FullIdx m → E) → ℕ → Prop where
  | zero : Pieces p (fun _ => 0) 0
  | atom (x : V) (y : Dual K V) {f n} : p f n → Pieces p (fun a => f a • y.smulRight x) n
  | add {F G : FullIdx m → E} {n r : ℕ} : Pieces p F n → Pieces p G r →
      Pieces p (fun a => F a + G a) (n + r)
  | mono {F : FullIdx m → E} {n r : ℕ} : Pieces p F n → n ≤ r → Pieces p F r

variable {p : Arr K m → ℕ → Prop} {F G : FullIdx m → Module.End K V} {n r : ℕ}

theorem Pieces.congr (hf : Pieces p F n) (he : ∀ a, F a = G a) : Pieces p G n :=
  by rw [← funext he]; exact hf

theorem Pieces.sum {I : Type} (S : Finset I) (A : I → FullIdx m → E)
    (c : I → ℕ) (h : ∀ t ∈ S, Pieces p (A t) (c t)) :
    Pieces p (fun a => ∑ t ∈ S, A t a) (∑ t ∈ S, c t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Pieces.zero (m := m) (V := V) (p := p))
  | @insert t S ht ih =>
    simp only [sum_insert ht]
    exact (h t (mem_insert_self _ _)).add (ih (fun u hu => h u (mem_insert_of_mem hu)))

theorem Pieces.sum_const {I : Type} (S : Finset I) (A : I → FullIdx m → E)
    (h : ∀ t ∈ S, Pieces p (A t) n) :
    Pieces p (fun a => ∑ t ∈ S, A t a) (S.card * n) := by
  simpa using Pieces.sum S A (fun _ => n) h

theorem Pieces.lift {W : Type} [AddCommGroup W] [Module K W]
    (hf : Pieces p F n) (u : V →ₗ[K] W) (v : W →ₗ[K] V) :
    Pieces p (fun a => u.comp ((F a).comp v)) n := by
  revert u v; induction hf with
  | zero => intro u v; simpa using (Pieces.zero (V := W) (p := p))
  | atom x y h => intro u v; exact (Pieces.atom (u x) (y.comp v) h).congr fun a => by ext; simp
  | add _ _ hi hj => intro u v; simpa only [LinearMap.add_comp, LinearMap.comp_add] using (hi u v).add (hj u v)
  | mono _ hn ih => exact fun u v => (ih u v).mono hn

end FlatteningBorderRank.Paths
