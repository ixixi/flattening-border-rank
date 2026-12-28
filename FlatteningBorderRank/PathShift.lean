module

public import FlatteningBorderRank.PathPieces

/-! # Extending the off-diagonal blocks one site at a time -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Finset

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [AddCommGroup Z] [Module K Z]
variable {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)} {i : Fin d}
    {p : Prices m K} {F : FullIdx m → Module.End K V} {n : ℕ}

theorem Pieces.shift_left (hf : Pieces (p s) F n) (hp : Appendable p) (hi : i ∉ s)
    (B : Fin (m i) → V →ₗ[K] W) (u : W →ₗ[K] Z) (v : Z →ₗ[K] V) :
    Pieces (p (insert i s)) (fun a => u.comp ((B (a i)).comp ((F a).comp v))) (finrank K W * n) := by
  induction hf with
  | zero => simpa using (Pieces.zero (V := Z) (p := p (insert i s)))
  | @atom x y f n h =>
    let e := Module.finBasis K W
    let A := fun (j : Fin (finrank K W)) (a : FullIdx m) =>
      (e.coord j (B (a i) x) * f a) • (y.comp v).smulRight (u (e j))
    have hs := Pieces.sum_const univ A (fun j _ => Pieces.atom (u (e j)) (y.comp v)
      (hp hi h (fun b => e.coord j (B b x))))
    rw [card_univ, Fintype.card_fin] at hs
    refine hs.congr fun a => ?_
    ext z
    have he := congrArg u (e.sum_repr (B (a i) x))
    rw [map_sum] at he
    simp only [map_smul] at he
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, map_smul, Basis.coord_apply, ← he, Finset.smul_sum]
    exact sum_congr rfl fun j _ => by simp only [smul_smul, mul_comm, mul_left_comm]
  | add _ _ ha hb => simpa only [mul_add, LinearMap.add_comp, LinearMap.comp_add] using ha.add hb
  | mono _ hn ih => exact ih.mono (Nat.mul_le_mul_left _ hn)

theorem Pieces.shift_right (hf : Pieces (p s) F n) (hp : Appendable p) (hi : i ∉ s)
    (B : Fin (m i) → W →ₗ[K] V) (u : V →ₗ[K] Z) (v : Z →ₗ[K] W) :
    Pieces (p (insert i s)) (fun a => u.comp ((F a).comp ((B (a i)).comp v))) (finrank K W * n) := by
  induction hf with
  | zero => simpa using (Pieces.zero (V := Z) (p := p (insert i s)))
  | @atom x y f n h =>
    let e := Module.finBasis K W
    let A := fun (j : Fin (finrank K W)) (a : FullIdx m) =>
      (y (B (a i) (e j)) * f a) • ((e.coord j).comp v).smulRight (u x)
    have hs := Pieces.sum_const univ A (fun j _ => Pieces.atom (u x) ((e.coord j).comp v)
      (hp hi h (fun b => y (B b (e j)))))
    rw [card_univ, Fintype.card_fin] at hs
    refine hs.congr fun a => ?_
    ext z
    have he := congrArg (y.comp (B (a i))) (e.sum_repr (v z))
    rw [map_sum] at he
    simp only [LinearMap.comp_apply, map_smul] at he
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, map_sum, map_smul, Basis.coord_apply, ← he, Finset.sum_smul, Finset.smul_sum]
    exact sum_congr rfl fun j _ => by simp only [smul_smul, smul_eq_mul, mul_comm, mul_left_comm]
  | add _ _ ha hb => simpa only [mul_add, LinearMap.add_comp, LinearMap.comp_add] using ha.add hb
  | mono _ hn ih => exact ih.mono (Nat.mul_le_mul_left _ hn)

end FlatteningBorderRank.Paths
