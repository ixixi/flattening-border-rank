module

public import FlatteningBorderRank.PathFlag
public import FlatteningBorderRank.PathShift

/-! # A split at one site and the two off-diagonal blocks -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Finset Submodule

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)} {i : Fin d}
    {T : Choices m (Module.End K V)} {U W : Submodule K V}
local notation "E" => Module.End K V

theorem Cross.mono {t : Finset (Fin d)} (hc : Cross s T) (ht : t ⊆ s) : Cross t T :=
  fun j hj k hk => hc j (ht hj) k (ht hk)

theorem word_step (hc : Cross s T) (hi : i ∈ s) (a : FullIdx m) :
    word hc a = T i (a i) * word (hc.mono (erase_subset i s)) a ∧
    word hc a = word (hc.mono (erase_subset i s)) a * T i (a i) := by
  exact ⟨(mul_noncommProd_erase _ hi (fun j => T j (a j)) _ _).symm, (noncommProd_erase_mul _ hi (fun j => T j (a j)) _ _).symm⟩

def block (H : IsCompl U W) (T : Choices m E) : Choices m (End K U) :=
  fun i b => (U.projectionOnto W H).comp ((T i b).comp U.subtype)

theorem proj_comm (H : IsCompl U W) {A : E} (hu : Stable A U) (hw : Stable A W)
    (x : V) : U.projection W H (A x) = A (U.projection W H x) := by
  have he : U.projection W H x + W.projection U H.symm x = x :=
    DFunLike.congr_fun (projection_add_projection_eq_id H) x
  calc
    _ = U.projection W H (A (U.projection W H x + W.projection U H.symm x)) :=
      by rw [he]
    _ = _ := by rw [map_add, map_add, projection_apply_of_mem_left H
      (hu _ (projection_apply_mem H _)), projection_apply_of_mem_right H
      (hw _ (projection_apply_mem H.symm _)), add_zero]

def Respects (s : Finset (Fin d)) (T : Choices m E) (U : Submodule K V) : Prop :=
  ∀ i ∈ s, ∀ b, Stable (T i b) U

theorem block_cross (hc : Cross s T) (H : IsCompl U W) (hu : Respects (s.erase i) T U)
    (hw : Respects (s.erase i) T W) : Cross s (block H T) := by
  have h (j) (hj : j ∈ s) (k) (hk : k ∈ s) (hjk : j ≠ k) (he : k ≠ i) (b c) :
      Commute (block H T j b) (block H T k c) := by
    have hk' := mem_erase.mpr ⟨he,hk⟩
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change U.projection W H (T j b (U.projection W H (T k c x))) =
      U.projection W H (T k c (U.projection W H (T j b x)))
    rw [projection_apply_of_mem_left H (hu k hk' c x x.property),
      show T j b (T k c x) = T k c (T j b x) from DFunLike.congr_fun (hc j hj k hk hjk b c).eq (x : V),
      proj_comm H (hu k hk' c) (hw k hk' c), proj_comm H (hu k hk' c) (hw k hk' c),
      projection_apply_of_mem_left H (projection_apply_mem H _)]
  intro j hj k hk hjk b c
  by_cases e : k = i
  · subst k
    exact (h i hk j hj hjk.symm hjk c b).symm
  exact h j hj k hk hjk e b c

theorem block_word (H : IsCompl U W) (hc : Cross s T) (hb : Cross s (block H T))
    (hu : Respects s T U) (hw : Respects s T W) (a : FullIdx m) (x : V) :
    ↑(word hb a (U.projectionOnto W H x)) = U.projection W H (word hc a x) ∧
    ↑(word hb a (U.projectionOnto W H x)) = word hc a (U.projection W H x) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    unfold word
    erw [noncommProd_empty, noncommProd_empty]
    exact ⟨rfl,rfl⟩
  | @insert j s hj ih =>
    have ht := subset_insert j s
    obtain ⟨h₁,h₂⟩ := ih (hc.mono ht) (hb.mono ht) (fun i hi => hu i (ht hi))
      (fun i hi => hw i (ht hi)) x
    have he : word hc a = T j (a j) * word (hc.mono ht) a := noncommProd_insert_of_notMem _ _ _ _ hj
    have he' : word hb a = block H T j (a j) * word (hb.mono ht) a :=
      noncommProd_insert_of_notMem _ _ _ _ hj
    rw [he,he',mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp]
    have hju := hu j (mem_insert_self _ _) (a j)
    have hjw := hw j (mem_insert_self _ _) (a j)
    simp only [block, LinearMap.comp_apply, subtype_apply, coe_projectionOnto_apply]
    rw [projection_apply_of_mem_left H (hju _ (Subtype.property _)), proj_comm H hju hjw]
    exact ⟨congrArg _ h₁, congrArg _ h₂⟩

theorem block_diag (H : IsCompl U W) (hc : Cross s T) (hb : Cross s (block H T)) (hi : i ∈ s)
    (hu : Respects (s.erase i) T U) (hw : Respects (s.erase i) T W) (a : FullIdx m) (x : V) :
    ↑(word hb a (U.projectionOnto W H x)) = U.projection W H (word hc a (U.projection W H x)) := by
  have h := (block_word H (hc.mono (erase_subset i s)) (hb.mono (erase_subset i s)) hu hw a x).2
  rw [(word_step hc hi a).1, (word_step hb hi a).1, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [block, LinearMap.comp_apply, subtype_apply, coe_projectionOnto_apply, h]


variable [FiniteDimensional K V]

theorem blocks (hc : Cross s T) (hi : i ∈ s) (H : IsCompl U W)
    (hu : Respects (s.erase i) T U) (hw : Respects (s.erase i) T W)
    {p : Prices m K} (hp : Appendable p) {n r : ℕ}
    (h₁ : Pieces (p s) (word (block_cross hc H hu hw)) n)
    (h₂ : Pieces (p s) (word (block_cross hc H.symm hw hu)) r)
    (h₃ : Pieces (p (s.erase i)) (word ((block_cross hc H hu hw).mono (erase_subset i s))) n) :
    Pieces (p s) (word hc) (n+r+finrank K W*n+finrank K W*n) := by
  let L := U.projectionOnto W H
  let R := W.projectionOnto U H.symm
  have h₄ := h₃.shift_left hp (notMem_erase i s)
    (fun b => R.comp ((T i b).comp U.subtype)) W.subtype L
  have h₅ := h₃.shift_right hp (notMem_erase i s)
    (fun b => L.comp ((T i b).comp W.subtype)) U.subtype R
  rw [insert_erase hi] at h₄ h₅
  refine (((h₁.lift U.subtype L).add (h₂.lift W.subtype R)).add h₄ |>.add h₅).congr fun a => ?_
  ext x
  have h₆ := block_word H (hc.mono (erase_subset i s))
    ((block_cross hc H hu hw).mono (erase_subset i s)) hu hw a
  have h₇ (z : V) : U.projection W H z + W.projection U H.symm z = z :=
    DFunLike.congr_fun (projection_add_projection_eq_id H) z
  simp only [L, R, LinearMap.comp_apply, LinearMap.add_apply, subtype_apply, coe_projectionOnto_apply]
  rw [block_diag H hc _ hi hu hw, block_diag H.symm hc _ hi hw hu, (h₆ x).2,
    (h₆ (T i (a i) (W.projection U H.symm x))).1]
  have e₁ (z : V) : T i (a i) (word (hc.mono (erase_subset i s)) a z) = word hc a z :=
    DFunLike.congr_fun (word_step hc hi a).1.symm z
  have e₂ (z : V) : word (hc.mono (erase_subset i s)) a (T i (a i) z) = word hc a z :=
    DFunLike.congr_fun (word_step hc hi a).2.symm z
  rw [e₁,e₂]
  rw [add_right_comm (U.projection W H _) (W.projection U H.symm _), h₇,
    add_assoc, add_comm (W.projection U H.symm _), h₇, ← map_add, h₇]

theorem fitting_split (hl : ¬ LocalAt s T i) :
    ∃ U W : Submodule K V, IsCompl U W ∧ 0 < finrank K U ∧ 0 < finrank K W ∧
      Respects (s.erase i) T U ∧ Respects (s.erase i) T W := by
  unfold LocalAt at hl
  push Not at hl
  obtain ⟨A,ha,hn,hn'⟩ := hl
  obtain ⟨n,hc,hp⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow A).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨_,_,hc,Nat.pos_of_ne_zero (fun e => hn ?_),Nat.pos_of_ne_zero (fun e => hn' ⟨n, ?_⟩),
    ?_,?_⟩
  · exact (isUnit_pow_iff hp.ne').mp
      ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (Submodule.finrank_eq_zero.mp e))
  · exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp e)
  · intro j hj b x hx
    obtain ⟨e,h⟩ := mem_erase.mp hj
    have he : (A^n) (T j b x) = T j b ((A^n) x) :=
      DFunLike.congr_fun ((ha j h e.symm b).pow_left n).eq x
    rw [LinearMap.mem_ker, he, LinearMap.mem_ker.mp hx, map_zero]
  · rintro j hj b _ ⟨x,rfl⟩
    obtain ⟨e,h⟩ := mem_erase.mp hj
    exact ⟨T j b x,DFunLike.congr_fun ((ha j h e.symm b).pow_left n).eq x⟩

end FlatteningBorderRank.Paths
