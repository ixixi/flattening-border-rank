module

public import FlatteningBorderRank.PathTriangle
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # A common flag in the absence of a spectral split -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Finset

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)} {i : Fin d}
local notation "E" => Module.End K V

def Stable (A : E) (U : Submodule K V) : Prop := ∀ x ∈ U, A x ∈ U
def Away (s : Finset (Fin d)) (T : Choices m E) (i : Fin d) (D : E) : Prop :=
  ∀ j ∈ s, i ≠ j → ∀ b, Commute D (T j b)

def LocalAt (s : Finset (Fin d)) (T : Choices m E) (i : Fin d) : Prop :=
  ∀ D, Away s T i D → ¬ IsUnit D → IsNilpotent D

variable [FiniteDimensional K V] {N : Choices m (Module.End K V)}

theorem maximal_space {U : Submodule K V} (P : Submodule K V → Prop)
    (hex : ∃ W, W < U ∧ P W) :
    ∃ W, W < U ∧ P W ∧ ∀ Z, W < Z → P Z → Z ≤ U → U ≤ Z := by
  classical
  let p : ℕ → Prop := fun n => ∃ W, W < U ∧ P W ∧ finrank K W = n
  obtain ⟨A,ha,hA⟩ := hex
  have h : p (finrank K A) := ⟨A, ha,hA,rfl⟩
  obtain ⟨W,hw,hW,hf⟩ := Nat.findGreatest_spec (Submodule.finrank_mono ha.le) h
  refine ⟨W,hw,hW,fun Z hz hZ hu => ?_⟩
  by_contra hn
  exact Nat.findGreatest_is_greatest
    (hf ▸ Submodule.finrank_lt_finrank_of_lt hz) (Submodule.finrank_mono hu)
    ⟨Z,lt_of_le_not_ge hu hn,hZ,rfl⟩

theorem LocalAt.singular_add (hl : LocalAt s N i)
    {A B : E} (ha : Away s N i A) (hb : Away s N i B)
    (hna : ¬ IsUnit A) (hnb : ¬ IsUnit B) : ¬ IsUnit (A+B) := by
  intro h
  let R : E := ↑h.unit⁻¹
  have hinv : R * (A+B) = 1 := by change ↑h.unit⁻¹ * (A+B) = _; exact h.unit.inv_mul
  have hr : Away s N i R := fun j hj e b =>
    Commute.units_inv_left (u := h.unit) ((ha j hj e b).add_left (hb j hj e b))
  have hn := hl (R * A) (fun j hj e b => (hr j hj e b).mul_left (ha j hj e b))
    (fun hh => hna (IsUnit.mul_iff.mp hh).2)
  apply hnb
  have hu := hn.isUnit_one_sub
  rw [mul_add] at hinv
  rw [← hinv, add_sub_cancel_left] at hu
  exact (IsUnit.mul_iff.mp hu).2

variable [Nontrivial V]

/-- All admissible operator images of x modulo Z, or just the singular ones. -/
def cyclic (hl : LocalAt s N i) (U Z : Submodule K V) (x : V) (p : Prop) : Submodule K V where
  carrier := {v | ∃ A : E, Away s N i A ∧ Stable A U ∧ Stable A Z ∧ (p → ¬ IsUnit A) ∧
    v - A x ∈ Z}
  zero_mem' := ⟨0,fun _ _ _ _ => Commute.zero_left _,fun _ _ => U.zero_mem,fun _ _ => Z.zero_mem,
    fun _ => not_isUnit_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨A,ha,hu,hz,hn,hx⟩ ⟨B,hb,hv,hw,hm,hy⟩
    refine ⟨A+B,fun j hj e b => (ha j hj e b).add_left (hb j hj e b),
      fun u h => U.add_mem (hu u h) (hv u h),fun z h => Z.add_mem (hz z h) (hw z h),
      fun hp => hl.singular_add ha hb (hn hp) (hm hp), ?_⟩
    rw [LinearMap.add_apply, add_sub_add_comm]
    exact Z.add_mem hx hy
  smul_mem' := by
    rintro a v ⟨A,ha,hu,hz,hn,hx⟩
    refine ⟨a • A,fun j hj e b => (ha j hj e b).smul_left a,
      fun u h => U.smul_mem _ (hu u h),fun z h => Z.smul_mem _ (hz z h),fun hp h => ?_,?_⟩
    · rw [Algebra.smul_def] at h
      exact hn hp (IsUnit.mul_iff.mp h).2
    · rw [LinearMap.smul_apply, ← smul_sub]
      exact Z.smul_mem _ hx

theorem site_drop {U Z : Submodule K V} (hl : LocalAt s N i) (hc : Cross s N)
    (hi : i ∈ s) (hns : ∀ b, ¬ IsUnit (N i b)) (hz : Z < U)
    (hu : ∀ b, Stable (N i b) U) (hZ : ∀ b, Stable (N i b) Z)
    (hmax : ∀ W, Z < W → (∀ b, Stable (N i b) W) → W ≤ U → U ≤ W) :
    ∀ b, ∀ v ∈ U, N i b v ∈ Z := by
  obtain ⟨x,hx,hxz⟩ := Set.exists_of_ssubset (show (Z : Set V) ⊂ U from hz)
  let C := cyclic hl U Z x
  have hle (p) : Z ≤ C p := fun z hz' =>
    ⟨0,fun _ _ _ _ => Commute.zero_left _,fun _ _ => U.zero_mem,fun _ _ => Z.zero_mem,
      fun _ => not_isUnit_zero, by simpa using hz'⟩
  have hsub (p) : C p ≤ U := by
    rintro v ⟨A,_,ha,_,_,hv⟩
    simpa using U.add_mem (hz.le hv) (ha x hx)
  have himg (p) (b) : ∀ v ∈ C p, N i b v ∈ C True := by
    rintro v ⟨A,hA,h₁,h₂,_,hv⟩
    refine ⟨N i b * A,fun j hj e c => (hc i hi j hj e b c).mul_left (hA j hj e c),
      fun u h => hu b _ (h₁ u h),fun z h => hZ b _ (h₂ z h),
      fun _ h => hns b (IsUnit.mul_iff.mp h).1,?_⟩
    rw [mul_apply_eq_comp, ← map_sub]
    exact hZ b _ hv
  have hstab (p) (b) : Stable (N i b) (C p) := by
    intro v hv
    obtain ⟨A,hA,h₁,h₂,hn,h⟩ := himg p b v hv
    exact ⟨A,hA,h₁,h₂,fun _ => hn trivial,h⟩
  have hx' : x ∈ C False := ⟨1,fun _ _ _ _ => Commute.one_left _,fun _ h => h,fun _ h => h,
    False.elim, by simp⟩
  have h₁ := hmax (C False) (lt_of_le_not_ge (hle _) (fun h => hxz (h hx'))) (hstab _) (hsub _)
  have h₂ : C True ≤ Z := by
    by_contra hn
    obtain ⟨A,hA,_,hB,hne,hm⟩ :=
      hmax (C True) (lt_of_le_not_ge (hle _) hn) (hstab _) (hsub _) hx
    obtain ⟨n, hn⟩ := hl A hA (hne trivial)
    have he (k : ℕ) : x - (A^k) x ∈ Z := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ← sub_add_sub_cancel x (A x), ← map_sub]
        exact Z.add_mem hm (hB _ ih)
    exact hxz (by simpa [hn] using he n)
  exact fun b v hv => h₂ (himg _ b _ (h₁ hv))

theorem family_drop (hc : Cross s N) (hl : ∀ i ∈ s, LocalAt s N i)
    (hns : ∀ i ∈ s, ∀ b, ¬ IsUnit (N i b))
    (U : Submodule K V) (hu : U ≠ ⊥) (hU : ∀ i ∈ s, ∀ b, Stable (N i b) U) :
    ∃ W : Submodule K V, W < U ∧ ∀ i ∈ s, ∀ b, ∀ v ∈ U, N i b v ∈ W := by
  let P := fun W : Submodule K V => ∀ i ∈ s, ∀ b, Stable (N i b) W
  obtain ⟨W,hw,hW,hmax⟩ := maximal_space (U := U) P
    ⟨⊥,bot_lt_iff_ne_bot.mpr hu,fun _ _ _ v hv => by simp [show v = 0 from hv]⟩
  refine ⟨W,hw,fun i hi => ?_⟩
  let R := fun Z : Submodule K V => W ≤ Z ∧ ∀ b, Stable (N i b) Z
  obtain ⟨Z,hz,⟨hwz,hZ⟩,hm⟩ := maximal_space (U := U) R ⟨W,hw,le_rfl,hW i hi⟩
  have hd := site_drop (hl i hi) hc hi (hns i hi) hz (hU i hi) hZ
    (fun B hb hB => hm B hb ⟨hwz.trans hb.le,hB⟩)
  let D : Set V := {x | x ∈ W ∨ ∃ (b : Fin (m i)) (v : V), v ∈ U ∧ x = N i b v}
  let B := Submodule.span K D
  have hwb : W ≤ B := fun _ h => Submodule.subset_span (s := D) (Or.inl h)
  have hbz : B ≤ Z := by
    apply Submodule.span_le.mpr
    rintro x (h | ⟨b,v,hv,rfl⟩)
    · exact hwz h
    · exact hd b v hv
  have hb : P B := by
    intro j hj c
    change B ≤ B.comap (N j c)
    apply Submodule.span_le.mpr
    rintro x (h | ⟨b,v,hv,rfl⟩)
    · exact hwb (hW j hj c x h)
    · change N j c (N i b v) ∈ B
      apply Submodule.subset_span (s := D)
      right
      by_cases he : i = j
      · subst j
        exact ⟨c,_,hU i hi b v hv,rfl⟩
      · exact ⟨b,_,hU j hj c v hv,DFunLike.congr_fun (hc i hi j hj he b c).eq.symm v⟩
  have hbw : B ≤ W := by
    by_contra hn
    exact hz.not_ge ((hmax B (lt_of_le_not_ge hwb hn) hb (hbz.trans hz.le)).trans hbz)
  exact fun b v hv => hbw (Submodule.subset_span (s := D) (Or.inr ⟨b,v,hv,rfl⟩))

theorem flag_exists (hc : Cross s N) (hl : ∀ i ∈ s, LocalAt s N i)
    (hns : ∀ i ∈ s, ∀ b, ¬ IsUnit (N i b)) :
    ∃ L : Submodule K E, Lowers (L : Set E) ∧ ∀ i ∈ s, ∀ b, N i b ∈ L := by
  let D : Set E := {A | ∃ i ∈ s, ∃ b, A = N i b}
  let L := Submodule.span K D
  have hm : ∀ i ∈ s, ∀ b, N i b ∈ L :=
    fun i hi b => Submodule.subset_span (s := D) ⟨i,hi,b,rfl⟩
  refine ⟨L,fun U hu hU => ?_,hm⟩
  obtain ⟨W,hw,hW⟩ := family_drop hc hl hns U hu
    (fun i hi b => hU (N i b) (hm i hi b))
  refine ⟨W,hw,fun A hA v hv => ?_⟩
  have hle : L ≤ W.comap (LinearMap.applyₗ v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,b,rfl⟩
    exact hW i hi b v hv
  exact hle hA

theorem local_triangular [CharZero K] {T : Choices m E} (hc : Cross s T)
    (hl : ∀ i ∈ s, LocalAt s T i) (he : ∀ i ∈ s, ∀ b, ∃ t : K, ¬ IsUnit (T i b - t • 1))
    (w : ℕ → ℕ) : Pieces (Packet w s) (word hc) (total w (finrank K V)) := by
  classical
  choose! c hc' using he
  let B : Choices m E := fun i b => T i b - c i b • 1
  have hb : Cross s B := fun i hi j hj e b a =>
    ((hc i hi j hj e b a).sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)
  have hloc : ∀ i ∈ s, LocalAt s B i := by
    intro i hi D hD
    apply hl i hi D
    intro j hj e b
    have h := (hD j hj e b).add_right ((Commute.one_right _).smul_right (c j b))
    simpa only [B, sub_add_cancel] using h
  obtain ⟨L,hL,hm⟩ := flag_exists hb hloc hc'
  exact triangular hc c B hb (fun i _ b => (add_sub_cancel _ _).symm) L hL hm w

end FlatteningBorderRank.Paths
