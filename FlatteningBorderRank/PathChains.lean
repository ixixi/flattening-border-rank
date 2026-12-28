module

public import FlatteningBorderRank.PathPacket
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Projection

/-! # Counting the entries used by powers on a common flag -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Finset Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

/-- Every nonzero invariant subspace admits a strict step down. -/
def Lowers (N : Set E) : Prop :=
  ∀ U : Submodule K V, U ≠ ⊥ → (∀ A ∈ N, ∀ x ∈ U, A x ∈ U) →
    ∃ W : Submodule K V, W < U ∧ ∀ A ∈ N, ∀ x ∈ U, A x ∈ W

/-- An identity on N with at most n rank-one terms of degree h. -/
inductive Chains (N : Set E) (h : ℕ) : (E → E) → ℕ → Prop where
  | zero : Chains N h (fun _ => 0) 0
  | atom (x : V) (y : Dual K V) (b : ℕ → Dual K E) :
      Chains N h (fun A => (∏ j ∈ range h, b j A) • y.smulRight x) 1
  | add {F G : E → E} {n r : ℕ} : Chains N h F n → Chains N h G r →
      Chains N h (fun A => F A + G A) (n + r)
  | change {F G : E → E} {n r : ℕ} : Chains N h F n → (∀ A ∈ N, F A = G A) → n ≤ r →
      Chains N h G r

theorem Chains.step {N : Set E} {h n : ℕ} {F : E → E} (hf : Chains N h F n)
    (v : V) (f : Dual K V) :
    Chains N (h+1) (fun A => F A * f.smulRight (A v)) n := by
  induction hf with
  | zero => simpa using (Chains.zero (N := N) (h := h+1))
  | atom x y b =>
    let g : ℕ → Dual K E := Function.update b h (y.comp (LinearMap.applyₗ v))
    refine (Chains.atom x f g).change (fun A _ => ?_) le_rfl
    rw [prod_range_succ]
    have he : (∏ j ∈ range h, g j A) = ∏ j ∈ range h, b j A :=
      prod_congr rfl fun j hj => by simp [g, Function.update_of_ne (mem_range.mp hj).ne]
    rw [he]
    ext w
    simp [g, smul_smul, mul_comm, mul_assoc]
  | add _ _ hi hj => simpa only [add_mul] using hi.add hj
  | change _ he hn ih => exact ih.change (fun A ha => by rw [he A ha]) hn

variable [FiniteDimensional K V]

theorem Lowers.chains_aux {N : Set E} (hN : Lowers N)
    (q : ℕ) (U : Submodule K V) (hU : finrank K U ≤ q)
    (hs : ∀ A ∈ N, ∀ x ∈ U, A x ∈ U) (F : E) (hF : ∀ x, F x ∈ U) (h : ℕ) :
    Chains N h (fun A => A^h * F) (q.choose (h+1)) := by
  induction q generalizing U F h with
  | zero =>
    have he : U = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hz : F = 0 := LinearMap.ext fun x => by simpa [he] using hF x
    simpa [hz] using (Chains.zero (N := N) (h := h))
  | succ q ih =>
    by_cases hu : U = ⊥
    · have hz : F = 0 := LinearMap.ext fun x => by simpa [hu] using hF x
      exact Chains.zero.change (fun A _ => by rw [hz, mul_zero]) (Nat.zero_le _)
    obtain ⟨Z,hz,hZ⟩ := hN U hu hs
    obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset (show (Z : Set V) ⊂ U from hz)
    obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K
      (show Z.mkQ x ≠ 0 by simpa using hx')
    let g := f.comp Z.mkQ
    have hg : g x = 1 := hf
    let W := U ⊓ LinearMap.ker g
    have hw : W < U := lt_of_le_not_ge inf_le_left (fun H => by
      have hh : g x = 0 := (H hx).2
      exact one_ne_zero (hg.symm.trans hh))
    have hwq : finrank K W ≤ q := by
      have := Submodule.finrank_lt_finrank_of_lt hw
      omega
    have hm : ∀ A ∈ N, ∀ v ∈ U, A v ∈ W :=
      fun A ha v hv => ⟨hs A ha v hv, by
        change f (Z.mkQ (A v)) = 0
        rw [show Z.mkQ (A v) = 0 by simpa only [← LinearMap.mem_ker, Submodule.ker_mkQ] using hZ A ha v hv, map_zero]⟩
    have hm' : ∀ A ∈ N, ∀ v ∈ W, A v ∈ W := fun A ha v hv => hm A ha v hv.1
    let y := g.comp F
    let B := F - y.smulRight x
    have hB : ∀ v, B v ∈ W := fun v =>
      ⟨U.sub_mem (hF v) (U.smul_mem _ hx), by simp [B, y, hg]⟩
    have hb := ih W hwq hm' B hB h
    rw [Nat.choose_succ_succ]
    suffices h₁ : Chains N h (fun A => A^h * y.smulRight x) (q.choose h) from
      (h₁.add hb).change (fun A _ => by rw [← mul_add, show y.smulRight x + B = F by
        dsimp [B]; abel]) le_rfl
    cases h with
    | zero =>
      simpa using (Chains.atom (N := N) (h := 0) x y (fun _ => 0))
    | succ h =>
      obtain ⟨W',hw'⟩ := W.exists_isCompl
      have hc := ih W hwq hm' (W.projection W' hw') (Submodule.projection_apply_mem hw') h
      refine (hc.step x y).change (fun A ha => ?_) le_rfl
      ext w
      simp only [mul_apply_eq_comp, LinearMap.smulRight_apply, map_smul, pow_succ,
        Submodule.projection_apply_of_mem_left hw' (hm A ha x hx)]

theorem Lowers.chains {N : Set E} (hN : Lowers N) (h : ℕ) :
    Chains N h (fun A => A^h) ((finrank K V).choose (h+1)) := by
  simpa using hN.chains_aux (finrank K V) ⊤ (by simp)
    (fun _ _ _ _ => Submodule.mem_top) 1 (fun _ => Submodule.mem_top) h

end FlatteningBorderRank.Paths
