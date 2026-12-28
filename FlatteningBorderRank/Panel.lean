module

public import FlatteningBorderRank.Pivot

/-! # From the pivot to a matrix product -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Pivot
open SimApprox

variable {d r : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [NontriviallyNormedField 𝕂]
  {X : Arr 𝕂 m} (p : Pivot X r)

def G : Finset (Fin d) := (p.P ∪ p.Q)ᶜ

def base : Matrix (Fin r) (Fin r) 𝕂 := minor X p.P p.Q p.w p.u p.v

theorem P_nonempty (hr : 2 ≤ r) : p.P.Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  apply p.det
  apply Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
  funext j
  simp only [minor, Matrix.of_apply, slice]
  apply congrArg (evalAt X)
  funext i
  simp [mix, he]

variable {I J : Type}

/-- A rectangular panel with arbitrary row and column samples and the same probes on G. -/
def panel (w : Probe 𝕂 m) (u : I → FullIdx m) (v : J → FullIdx m) : Matrix I J 𝕂 :=
  Matrix.of fun i j => slice X p.P p.Q w (u i) (v j)

def rows (x : Probe 𝕂 m) (u : I → FullIdx m) (i : I) := mix p.P (pt (u i)) x
def cols (y : Probe 𝕂 m) (v : J → FullIdx m) (j : J) := mix p.Q (pt (v j)) y

theorem panel_sample {S : Finset (Fin d)} (hs : S ⊆ p.G)
    (x y : Probe 𝕂 m) (u : I → FullIdx m) (v : J → FullIdx m) :
    p.panel (mix S x y) u v = sample X (p.P ∪ S) (p.rows x u) (p.cols y v) := by
  ext i j
  simp only [panel, sample, Matrix.of_apply, slice, rows, cols]
  apply congrArg (evalAt X)
  funext k
  by_cases h : k ∈ S
  · have hk := Finset.mem_compl.mp (hs h)
    simp only [Finset.mem_union, not_or] at hk
    simp [mix, hk.1, hk.2, h]
  · by_cases hk : k ∈ p.P <;> simp [mix, h, hk]

theorem panel_pivot (hX : AllCuts r X) {S : Finset (Fin d)} (hs : S ⊆ p.G)
    (x y : Probe 𝕂 m) (u : I → FullIdx m) (v : J → FullIdx m) :
    p.panel (mix S x y) u v =
      p.panel (mix S x p.w) u p.v * p.base⁻¹ * p.panel (mix S p.w y) p.u v := by
  have he : p.base = sample X (p.P ∪ S) (p.rows p.w p.u) (p.cols p.w p.v) := by
    have hw : mix S p.w p.w = p.w := by funext i; simp [mix]
    have H := p.panel_sample hs p.w p.w p.u p.v
    rw [hw] at H
    exact H
  rw [p.panel_sample hs, p.panel_sample hs, p.panel_sample hs, he]
  exact sample_pivot hX _ _ _ (by rw [← he]; exact p.det) _ _

/-- The normalized square panel. Its value at the contraction probes is the identity. -/
def F (x : Probe 𝕂 m) := p.panel x p.u p.v * p.base⁻¹

@[simp] theorem F_base : p.F p.w = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.det)

theorem panel_congr {x y : Probe 𝕂 m} (hxy : ∀ i ∈ p.G, x i = y i)
    (u : I → FullIdx m) (v : J → FullIdx m) : p.panel x u v = p.panel y u v := by
  ext i j
  simp only [panel, Matrix.of_apply, slice]
  apply congrArg (evalAt X)
  funext k
  by_cases hp : k ∈ p.P
  · simp [mix, hp]
  by_cases hq : k ∈ p.Q
  · simp [mix, hq]
  simp [mix, hp, hq, hxy k (by simp [G, hp, hq])]

theorem F_congr {x y : Probe 𝕂 m} (hxy : ∀ i ∈ p.G, x i = y i) : p.F x = p.F y := by
  rw [F, F, p.panel_congr hxy]

theorem F_split (hX : AllCuts r X) {S : Finset (Fin d)} (hs : S ⊆ p.G)
    (x y : Probe 𝕂 m) :
    p.F (mix S x y) = p.F (mix S x p.w) * p.F (mix S p.w y) := by
  unfold F
  rw [p.panel_pivot hX hs, Matrix.mul_assoc _ _ p.base⁻¹]

theorem F_union (hX : AllCuts r X) {S T : Finset (Fin d)} (hs : S ⊆ p.G)
    (hst : Disjoint S T) (x : Probe 𝕂 m) :
    p.F (mix (S ∪ T) x p.w) = p.F (mix S x p.w) * p.F (mix T x p.w) := by
  have he : mix (S ∪ T) x p.w = mix S x (mix T x p.w) := by
    funext i
    by_cases h : i ∈ S <;> simp [mix, h]
  have hf : mix S p.w (mix T x p.w) = mix T x p.w := by
    funext i
    by_cases h : i ∈ S
    · simp [mix, h, Finset.disjoint_left.mp hst h]
    · simp [mix, h]
  rw [he, p.F_split hX hs, hf]

/-- The left and right outer factors only use the P and Q coordinates. -/
def readout (a : FullIdx m) : Matrix (Fin r) (Fin r) 𝕂 →ₗ[𝕂] 𝕂 where
  toFun F := ((p.panel p.w (fun _ : Unit => a) p.v * p.base⁻¹) * F *
    p.panel p.w p.u (fun _ : Unit => a)) () ()
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem readout_eval (hX : AllCuts r X) (a : FullIdx m) :
    X a = p.readout a (p.F (pt a)) := by
  let c := fun _ : Unit => a
  have h₁ := p.panel_pivot hX (S := ∅) (Finset.empty_subset _) p.w (pt a) c c
  have he (x y : Probe 𝕂 m) : mix ∅ x y = y := by funext i; simp [mix]
  simp only [he] at h₁
  have h₂ := p.panel_pivot hX (S := p.G) (Finset.Subset.refl _) (pt a) p.w p.u c
  have hw : mix p.G p.w p.w = p.w := by funext i; simp [mix]
  have ht : p.panel (mix p.G (pt a) p.w) p.u c = p.panel (pt a) p.u c :=
    p.panel_congr (fun i hi => by simp [mix, hi]) _ _
  have hb : p.panel (mix p.G (pt a) p.w) p.u p.v = p.panel (pt a) p.u p.v :=
    p.panel_congr (fun i hi => by simp [mix, hi]) _ _
  rw [ht, hb, hw] at h₂
  have h₀ : X a = p.panel (pt a) c c () () := by
    have hx : mix p.P (pt a) (mix p.Q (pt a) (pt a)) = (pt a : Probe 𝕂 m) := by
      funext i
      simp [mix]
    simp only [panel, Matrix.of_apply, c, slice, hx, evalAt_pt]
  rw [h₀, h₁, h₂, ← Matrix.mul_assoc]
  rfl

/-- All normalized panels lie in one subspace of dimension at most r. -/
theorem F_space (hX : AllCuts r X) :
    ∃ W : Submodule 𝕂 (Matrix (Fin r) (Fin r) 𝕂),
      Module.finrank 𝕂 W ≤ r ∧ ∀ x, p.F x ∈ W := by
  let S := p.P ∪ p.Q
  let M := flat S X
  let a := fun i j => mix p.P (pt (p.u i)) (pt (p.v j)) (𝕂 := 𝕂)
  let T : (Coord m S → 𝕂) →ₗ[𝕂] Matrix (Fin r) (Fin r) 𝕂 := {
    toFun := fun y => Matrix.of fun i j => ∑ u, coeff S (a i j) u * y u
    map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm] }
  let L := (LinearMap.mulRight 𝕂 p.base⁻¹).comp T
  refine ⟨M.mulVecLin.range.map L, (Submodule.finrank_map_le _ _).trans
    (M.finrank_range_mulVecLin.trans_le (hX S)), fun x => ?_⟩
  refine ⟨M.mulVecLin (coeff Sᶜ x), ⟨_, rfl⟩, ?_⟩
  change T _ * p.base⁻¹ = p.panel x p.u p.v * p.base⁻¹
  congr 1
  ext i j
  have hprobe : mix p.P (pt (p.u i)) (mix p.Q (pt (p.v j)) x) = mix S (a i j) x := by
    funext k
    by_cases h : k ∈ p.P <;> simp [mix, S, a, h]
  simp only [panel, Matrix.of_apply, slice, hprobe]
  simp only [Matrix.of_apply, evalAt_mix, T, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

end FlatteningBorderRank.Pivot
end
end
