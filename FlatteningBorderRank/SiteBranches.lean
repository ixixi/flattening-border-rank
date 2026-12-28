module

public import FlatteningBorderRank.SiteSplit

/-! # Separating two noncommuting directions on one site -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.SiteSystem

open SimApprox Module

variable {𝕂 : Type} [Field 𝕂] {d r : ℕ} {m : Fin d → ℕ} {S : Finset (Fin d)}
  (p : SiteSystem 𝕂 m S r)
local notation "Mat" => Square r 𝕂

/-- Extract a multiple of one direction into the readout. Extracting a second
direction from the remainder gives three systems with the same smaller space. -/
theorem split_sharp (i : Fin d) (hi : i ∈ Sᶜ) (b c : Fin (m i))
    (h : ¬ Commute (p.M i b) (p.M i c)) :
    ∃ u v w z : SiteSystem 𝕂 m S r, p.value = u.value + v.value ∧
      u.value = w.value + z.value ∧ finrank 𝕂 u.W < finrank 𝕂 p.W ∧
      finrank 𝕂 v.W < finrank 𝕂 u.W ∧ w.W = v.W ∧ z.W = v.W := by
  obtain ⟨f,hf,hf₀⟩ := separating_form h
  obtain ⟨g,hg,hg₀⟩ := separating_form (A := p.M i c) (B := p.M i b) (fun e => h e.symm)
  let W := p.W ⊓ LinearMap.ker f
  let V := W ⊓ LinearMap.ker g
  have hW : (1 : Mat) ∈ W := ⟨p.one, hf₀ 1 (Commute.one_left _)⟩
  have hV : (1 : Mat) ∈ V := ⟨hW, hg₀ 1 (Commute.one_left _)⟩
  have ho (j) (hj : j ∈ Sᶜ) (hji : j ≠ i) (a : Fin (m j)) : p.M j a ∈ V :=
    ⟨⟨p.mem j hj a, hf₀ _ (p.cross j hj i hi hji a c)⟩,
      hg₀ _ (p.cross j hj i hi hji a b)⟩
  have hB : p.M i c ∈ W := ⟨p.mem i hi c, hf₀ _ (Commute.refl _)⟩
  let T := fun a => p.M i a - f (p.M i a) • p.M i b
  let U := fun a => f (p.M i a) • (1 : Mat)
  let R := fun a => T a - g (p.M i a) • p.M i c
  let Z := fun a => g (p.M i a) • (1 : Mat)
  have ht (a) : T a ∈ W := by
    refine ⟨p.W.sub_mem (p.mem i hi a) (p.W.smul_mem _ (p.mem i hi b)), ?_⟩
    change f (T a) = 0
    simp [T, hf]
  have hr (a) : R a ∈ V := by
    refine ⟨W.sub_mem (ht a) (W.smul_mem _ hB), ?_⟩
    change g (R a) = 0
    simp [R, T, hg, hg₀ _ (Commute.refl _)]
  have hc (j) (hj : j ∈ Sᶜ) (hij : i ≠ j) (a y) : Commute (T a) (p.M j y) :=
    (p.cross i hi j hj hij a y).sub_left ((p.cross i hi j hj hij b y).smul_left _)
  let u := p.changeSite i hi T 1 W hW ht (fun j hj he a => (ho j hj he a).1) hc
  let v := p.changeSite i hi U (p.M i b) V hV (fun _ => V.smul_mem _ hV) ho
    fun _ _ _ _ _ => (Commute.one_left _).smul_left _
  let w := p.changeSite i hi R 1 V hV hr ho fun j hj he a y =>
    (hc j hj he a y).sub_left ((p.cross i hi j hj he c y).smul_left _)
  let z := p.changeSite i hi Z (p.M i c) V hV (fun _ => V.smul_mem _ hV) ho
    fun _ _ _ _ _ => (Commute.one_left _).smul_left _
  refine ⟨u, v, w, z, ?_, ?_, Submodule.finrank_lt_finrank_of_lt ?_,
    Submodule.finrank_lt_finrank_of_lt ?_, rfl, rfl⟩
  · funext a
    unfold u v
    erw [Pi.add_apply, change_value, change_value, value, ← Finset.mul_noncommProd_erase _ hi]
    simp only [T, U, one_mul, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      map_sub, sub_add_cancel]
  · funext a
    unfold u w z
    erw [Pi.add_apply, change_value, change_value, change_value]
    simp only [R, Z, one_mul, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      map_sub, sub_add_cancel]
  · refine lt_of_le_of_ne (show W ≤ p.W from inf_le_left) fun e => ?_
    have hm : p.M i b ∈ u.W := e.symm ▸ p.mem i hi b
    exact one_ne_zero (hf.symm.trans hm.2)
  · refine lt_of_le_of_ne (show V ≤ W from inf_le_left) fun e => ?_
    have hm : p.M i c ∈ v.W := e.symm ▸ hB
    exact one_ne_zero (hg.symm.trans hm.2)

/-- The second branch uses only scalar matrices on the chosen site. -/
theorem split_two (i : Fin d) (hi : i ∈ Sᶜ) (b c : Fin (m i))
    (h : ¬ Commute (p.M i b) (p.M i c)) :
    ∃ u v : SiteSystem 𝕂 m S r, p.value = u.value + v.value ∧
      finrank 𝕂 u.W + 1 ≤ finrank 𝕂 p.W ∧ finrank 𝕂 v.W + 2 ≤ finrank 𝕂 p.W := by
  obtain ⟨u, v, _, _, he, _, hu, hv, _⟩ := p.split_sharp i hi b c h
  exact ⟨u,v,he,hu,by omega⟩

/-- All three branches avoid both separated directions in the site matrices. -/
theorem split_three (i : Fin d) (hi : i ∈ Sᶜ) (b c : Fin (m i))
    (h : ¬ Commute (p.M i b) (p.M i c)) :
    ∃ u v w : SiteSystem 𝕂 m S r, p.value = u.value + v.value + w.value ∧
      finrank 𝕂 u.W + 2 ≤ finrank 𝕂 p.W ∧ finrank 𝕂 v.W + 2 ≤ finrank 𝕂 p.W ∧
      finrank 𝕂 w.W + 2 ≤ finrank 𝕂 p.W := by
  obtain ⟨u, v, w, z, he, hu, h₁, h₂, hw, hz⟩ := p.split_sharp i hi b c h
  refine ⟨w,z,v,by rw [he,hu],?_⟩
  rw [hw,hz]
  omega

/-- The reduced space still contains the identity. -/
theorem split_dim (hr : 0 < r) (i : Fin d) (hi : i ∈ Sᶜ) (b c : Fin (m i))
    (h : ¬ Commute (p.M i b) (p.M i c)) : 3 ≤ finrank 𝕂 p.W := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨_,v,_,_,hv⟩ := p.split_two i hi b c h
  have ht : Submodule.span 𝕂 {(1 : Mat)} ≤ v.W :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr v.one
  have hn := Submodule.finrank_mono ht
  rw [finrank_span_singleton (one_ne_zero : (1 : Mat) ≠ 0)] at hn
  omega

end FlatteningBorderRank.SiteSystem
end
end
