module

public import FlatteningBorderRank.Evaluation
public import SimApprox.Cut.Contraction
public import SimApprox.Core.Minors

/-! # Selecting a nonsingular minor supported on two small sets of axes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d r : ℕ} {m : Fin d → ℕ} {𝕂 : Type}

/-- On one side of the cut, retain fewer axes than the dimension of W.
Coordinates off that side may be redundant. -/
theorem contract_except_few [NontriviallyNormedField 𝕂]
    (W : Submodule 𝕂 (Arr 𝕂 m)) (hW : 0 < Module.finrank 𝕂 W) (P : Finset (Fin d)) :
    ∃ (B : Finset (Fin d)) (f : Probe 𝕂 m), B ⊆ P ∧
      (P \ B).card < Module.finrank 𝕂 W ∧
      Set.InjOn (productContract B (fun i => f i.val)) ↑W := by
  obtain ⟨w, hw⟩ := exists_axis_weights m
  obtain ⟨D, hc, hp⟩ := exists_pivot_rows W (fun a => ∑ i, w i (a i))
  obtain ⟨S, hs, hi⟩ := exists_separating_axes D (Finset.card_pos.mp (hW.trans_eq hc.symm))
  let B := P \ S
  have hB : Set.InjOn (fun a => (split_equiv m B a).2) ↑D := by
    intro a ha b hb hab
    apply hi a ha b hb
    intro i h
    have hiB : i ∈ Bᶜ := Finset.mem_compl.mpr fun he => (Finset.mem_sdiff.mp he).2 h
    exact congrFun hab ⟨i, hiB⟩
  obtain ⟨t, _, ht⟩ := exists_weighted_contraction W w hw D hc hp B hB
  refine ⟨B, fun i x => t ^ w i x, Finset.sdiff_subset, ?_, ht⟩
  apply lt_of_le_of_lt _ (hs.trans_eq hc)
  apply Finset.card_le_card
  intro i hi'
  obtain ⟨hiP, hiB⟩ := Finset.mem_sdiff.mp hi'
  exact by_contra fun hn => hiB (Finset.mem_sdiff.mpr ⟨hiP, hn⟩)

section Field
variable [Field 𝕂]

def slice (X : Arr 𝕂 m) (P Q : Finset (Fin d)) (w : Probe 𝕂 m) (a b : FullIdx m) : 𝕂 :=
  evalAt X (mix P (pt a) (mix Q (pt b) w))

def minor (X : Arr 𝕂 m) (P Q : Finset (Fin d)) (w : Probe 𝕂 m)
    (u v : Fin r → FullIdx m) : Matrix (Fin r) (Fin r) 𝕂 :=
  Matrix.of fun i j => slice X P Q w (u i) (v j)

theorem minor_swap (X : Arr 𝕂 m) {P Q : Finset (Fin d)} (h : Disjoint P Q)
    (w : Probe 𝕂 m) (u v : Fin r → FullIdx m) :
    minor X Q P w v u = (minor X P Q w u v).transpose := by
  ext i j
  unfold minor slice
  simp only [Matrix.of_apply, Matrix.transpose_apply]
  apply congrArg (evalAt X)
  funext k
  by_cases hk : k ∈ P
  · simp [mix, hk, Finset.disjoint_left.mp h hk]
  · simp [mix, hk]

theorem exists_minor {X : Arr 𝕂 m} {P : Finset (Fin d)}
    (h : r ≤ (flat P X).rank) (a : FullIdx m) :
    ∃ u v : Fin r → FullIdx m, (minor X P Pᶜ 0 u v).det ≠ 0 := by
  obtain ⟨u, v, hu⟩ := exists_nonsingular_minor (flat P X) h
  let p := split_equiv m P a
  let U := fun i => (split_equiv m P).symm (u i, p.2)
  let V := fun j => (split_equiv m P).symm (p.1, v j)
  refine ⟨U, V, ?_⟩
  suffices he : minor X P Pᶜ 0 U V = (flat P X).submatrix u v by rwa [he]
  ext i j
  change evalAt X _ = X ((split_equiv m P).symm (u i, v j))
  rw [← evalAt_pt X ((split_equiv m P).symm (u i, v j))]
  apply congrArg (evalAt X)
  funext k t
  by_cases hk : k ∈ P <;> simp [mix, pt, hk, U, V, split_equiv]

theorem contract_slice (X : Arr 𝕂 m) {P Q B : Finset (Fin d)} (hd : Disjoint P Q)
    (hB : B ⊆ P) (w f : Probe 𝕂 m) (a b : FullIdx m) :
    productContract B (fun i => f i.val) (fun u => slice X P Q w u b)
      (split_equiv m B a).2 = slice X (P \ B) Q (mix B f w) a b := by
  have hprobe :
      mix (P \ B) (pt a) (mix Q (pt b) (mix B f w)) =
        mix B f (mix P (pt a) (mix Q (pt b) w)) := by
    funext i
    by_cases hi : i ∈ B
    · simp [mix, hi, Finset.disjoint_left.mp hd (hB hi)]
    · simp [mix, hi]
  rw [productContract_apply, slice, hprobe,
    evalAt_expand B X f _ (split_equiv m B a).2]
  refine Finset.sum_congr rfl fun u _ => ?_
  apply congrArg ((coeff B f u) * ·)
  unfold slice
  apply congrArg (evalAt X)
  funext i
  by_cases hi : i ∈ B
  · simp [mix, hi, hB hi]
  · by_cases hiP : i ∈ P
    · funext t
      simp [mix, hi, hiP, pt, split_equiv]
    · simp [mix, hi, hiP]

end Field

variable [NontriviallyNormedField 𝕂]

theorem shrink_pivot {X : Arr 𝕂 m} {P Q : Finset (Fin d)} {w : Probe 𝕂 m}
    {u v : Fin r → FullIdx m} (hr : 0 < r) (hd : Disjoint P Q)
    (hp : (minor X P Q w u v).det ≠ 0) :
    ∃ (P' : Finset (Fin d)) (w' : Probe 𝕂 m) (u' : Fin r → FullIdx m),
      P' ⊆ P ∧ P'.card < r ∧ (minor X P' Q w' u' v).det ≠ 0 := by
  let Y : Fin r → Arr 𝕂 m := fun j a => slice X P Q w a (v j)
  let R : Arr 𝕂 m →ₗ[𝕂] (Fin r → 𝕂) := LinearMap.pi fun i => LinearMap.proj (u i)
  have hi : LinearIndependent 𝕂 Y := LinearIndependent.of_comp R
    (Matrix.linearIndependent_cols_of_det_ne_zero hp)
  let W := Submodule.span 𝕂 (Set.range Y)
  have hW : Module.finrank 𝕂 W = r := (finrank_span_eq_card hi).trans (Fintype.card_fin r)
  obtain ⟨B, f, hB, hs, hinj⟩ := contract_except_few W (hr.trans_eq hW.symm) P
  let g := productContract (m := m) B (fun i => f i.val)
  let A := Matrix.of fun a j => g (Y j) a
  have ha : A.rank = r :=
    A.finrank_span_range_col.symm.trans
      ((finrank_span_eq_card (hi.map_injOn g hinj)).trans (Fintype.card_fin r))
  obtain ⟨z, hz⟩ := select_rows A ha.symm.le
  let a := u ⟨0, hr⟩
  let u' := fun i => (split_equiv m B).symm ((split_equiv m B a).1, z i)
  refine ⟨P \ B, mix B f w, u', Finset.sdiff_subset, hs.trans_eq hW, ?_⟩
  have he : minor X (P \ B) Q (mix B f w) u' v = A.submatrix z id := by
    ext i j
    have h := contract_slice X hd hB w f (u' i) (v j)
    rw [show split_equiv m B (u' i) = _ from (split_equiv m B).apply_symm_apply _] at h
    exact h.symm
  rw [he]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hz.trans (Fintype.card_fin _).symm)))).ne_zero

/-- A compressed pivot keeps a full-rank minor on two short lists of axes. -/
structure Pivot (X : Arr 𝕂 m) (r : ℕ) where
  P : Finset (Fin d)
  Q : Finset (Fin d)
  disj : Disjoint P Q
  hP : P.card < r
  hQ : Q.card < r
  w : Probe 𝕂 m
  u : Fin r → FullIdx m
  v : Fin r → FullIdx m
  det : (minor X P Q w u v).det ≠ 0

theorem exists_pivot {X : Arr 𝕂 m} {P : Finset (Fin d)} (hr : 0 < r)
    (h : r ≤ (flat P X).rank) : Nonempty (Pivot X r) := by
  obtain ⟨a⟩ : Nonempty (FullIdx m) := by
    obtain ⟨u, v, _⟩ := exists_nonsingular_minor (flat P X) h
    exact ⟨(split_equiv m P).symm (u ⟨0, hr⟩, v ⟨0, hr⟩)⟩
  obtain ⟨u, v, hu⟩ := exists_minor h a
  obtain ⟨L, w, u', hl, hl', hp⟩ := shrink_pivot hr disjoint_compl_right hu
  have hd : Disjoint L Pᶜ := Disjoint.mono_left hl disjoint_compl_right
  have hp' : (minor X Pᶜ L w v u').det ≠ 0 := by rwa [minor_swap X hd, Matrix.det_transpose]
  obtain ⟨R, w', v', hr, hr', hq⟩ := shrink_pivot hr hd.symm hp'
  have hdis : Disjoint L R := hd.mono_right hr
  exact ⟨⟨L, R, hdis, hl', hr', w', u', v',
    by rwa [minor_swap X hdis.symm, Matrix.det_transpose]⟩⟩

end FlatteningBorderRank
end
end
