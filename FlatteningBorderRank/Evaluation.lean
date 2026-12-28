module

public import SimApprox.Cut.Reindex
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Product probes and exact elimination at a maximum-rank pivot -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d r : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [Field 𝕂]

abbrev Probe (𝕂 : Type) (m : Fin d → ℕ) := (i : Fin d) → Fin (m i) → 𝕂

/-- Take the first family on S and the second on its complement. -/
def mix (S : Finset (Fin d)) (x y : Probe 𝕂 m) : Probe 𝕂 m :=
  fun i => if i ∈ S then x i else y i

def pt (a : FullIdx m) : Probe 𝕂 m := fun i b => if a i = b then 1 else 0

def evalAt (X : Arr 𝕂 m) (x : Probe 𝕂 m) : 𝕂 :=
  ∑ a : FullIdx m, (∏ i, x i (a i)) * X a

@[simp] theorem evalAt_pt (X : Arr 𝕂 m) (a : FullIdx m) : evalAt X (pt a) = X a := by
  simp only [evalAt, pt, Fintype.prod_ite_zero, Finset.prod_const_one,
    ← funext_iff, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

def coeff (S : Finset (Fin d)) (x : Probe 𝕂 m) (u : Coord m S) : 𝕂 :=
  ∏ i : S, x i.val (u i)

theorem evalAt_mix (S : Finset (Fin d)) (X : Arr 𝕂 m) (x y : Probe 𝕂 m) :
    evalAt X (mix S x y) =
      ∑ v : Coord m Sᶜ, (∑ u : Coord m S, coeff S x u * flat S X u v) * coeff Sᶜ y v := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← (split_equiv m S).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [flat_apply_split, mul_right_comm]
  congr 1
  let f := fun i => mix S x y i (a i)
  change ∏ i, f i = _
  rw [← S.prod_mul_prod_compl f, ← S.prod_coe_sort f, ← Sᶜ.prod_coe_sort f]
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun i _ => by simp [f, mix, i.property, split_equiv]
  · exact Finset.prod_congr rfl fun i _ => by
      simp [f, mix, Finset.mem_compl.mp i.property, split_equiv]

theorem evalAt_expand (S : Finset (Fin d)) (X : Arr 𝕂 m) (x y : Probe 𝕂 m)
    (v : Coord m Sᶜ) :
    evalAt X (mix S x y) = ∑ u : Coord m S, coeff S x u *
      evalAt X (mix S (pt ((split_equiv m S).symm (u,v))) y) := by
  have he (u b : Coord m S) :
      coeff S (pt ((split_equiv m S).symm (u,v)) : Probe 𝕂 m) b = if u = b then 1 else 0 := by
    have ht : (fun i : S => ((split_equiv m S).symm (u,v)) i.val) = u :=
      congrArg Prod.fst ((split_equiv m S).apply_symm_apply (u,v))
    unfold coeff pt
    simp only [Fintype.prod_ite_zero, Finset.prod_const_one]
    change (if ∀ i : S, (fun j : S => ((split_equiv m S).symm (u,v)) j.val) i = b i
      then (1 : 𝕂) else 0) = _
    simp only [ht, ← funext_iff]
  simp only [evalAt_mix, he, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- A sampled flattening, with arbitrary product probes on each side. -/
def sample {I J : Type} (X : Arr 𝕂 m) (S : Finset (Fin d))
    (x : I → Probe 𝕂 m) (y : J → Probe 𝕂 m) : Matrix I J 𝕂 :=
  Matrix.of fun i j => evalAt X (mix S (x i) (y j))

theorem rank_sample {I J : Type} [Finite J] {X : Arr 𝕂 m} (hX : AllCuts r X)
    (S : Finset (Fin d)) (x : I → Probe 𝕂 m) (y : J → Probe 𝕂 m) :
    (sample X S x y).rank ≤ r := by
  let U := Matrix.of fun i u => coeff S (x i) u
  let V := Matrix.of fun v j => coeff Sᶜ (y j) v
  have he : sample X S x y = U * flat S X * V := by
    ext i j
    simp only [U, V, Matrix.mul_apply, Matrix.of_apply, sample, evalAt_mix]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (hX S))

theorem evalAt_pivot {X : Arr 𝕂 m} (hX : AllCuts r X) (S : Finset (Fin d))
    (u v : Fin r → Probe 𝕂 m) (hp : (sample X S u v).det ≠ 0) (x y : Probe 𝕂 m) :
    evalAt X (mix S x y) =
      (sample X S (fun _ : Unit => x) v * (sample X S u v)⁻¹ *
        sample X S u (fun _ : Unit => y)) () () := by
  let A := sample X S u v
  let B := sample X S u (fun _ : Unit => y)
  let C := sample X S (fun _ : Unit => x) v
  let D := sample X S (fun _ : Unit => x) (fun _ : Unit => y)
  let M := Matrix.fromBlocks A B C D
  have hM : M.rank ≤ r := by
    have he : M = sample X S (Sum.elim u (fun _ => x)) (Sum.elim v (fun _ => y)) := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [he]
    exact rank_sample hX S _ _
  have hz : M.det = 0 := by
    by_contra hne
    rw [Matrix.rank_of_det_ne_zero hne, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at hM
    omega
  let := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hp)
  rw [show M = Matrix.fromBlocks A B C D from rfl, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv, Matrix.det_unique (D - C * A⁻¹ * B), Matrix.sub_apply] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp)

theorem sample_pivot {I J : Type} {X : Arr 𝕂 m} (hX : AllCuts r X) (S : Finset (Fin d))
    (u v : Fin r → Probe 𝕂 m) (hp : (sample X S u v).det ≠ 0)
    (x : I → Probe 𝕂 m) (y : J → Probe 𝕂 m) :
    sample X S x y = sample X S x v * (sample X S u v)⁻¹ * sample X S u y := by
  ext i j
  exact evalAt_pivot hX S u v hp (x i) (y j)

end FlatteningBorderRank
end
end
