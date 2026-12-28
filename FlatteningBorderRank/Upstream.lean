module

public import FlatteningBorderRank.Panel
public import FlatteningBorderRank.Exceptions

/-! # The commuting representation for a tensor of bounded flattening ranks -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox

variable {d r : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [NontriviallyNormedField 𝕂]
    {X : Arr 𝕂 m}

namespace Pivot
variable (p : Pivot X r)

/-- Change a single probe from the contracting functional to coordinate evaluation. -/
def site (i : Fin d) (b : Fin (m i)) :=
  p.F (Function.update p.w i (fun c => if b = c then 1 else 0))

theorem site_apply (i : Fin d) (a : FullIdx m) :
    p.site i (a i) = p.F (mix {i} (pt a) p.w) := by
  unfold site
  apply congrArg p.F
  funext j
  by_cases h : j = i
  · subst j
    funext c
    simp [mix, pt]
  · simp [mix, h]

theorem site_commute (hX : AllCuts r X) (hr : 0 < r)
    (i : Fin d) (hi : i ∈ p.G) (j : Fin d) (hj : j ∈ p.G)
    (hne : i ≠ j) (b : Fin (m i)) (c : Fin (m j)) :
    Commute (p.site i b) (p.site j c) := by
  let a := Function.update (Function.update (p.u ⟨0, hr⟩) i b) j c
  have hai : a i = b := by simp [a, Function.update_of_ne hne]
  have haj : a j = c := by simp [a]
  have hdis : Disjoint ({i} : Finset (Fin d)) {j} := by simp [hne]
  change p.site i b * p.site j c = p.site j c * p.site i b
  rw [← hai, ← haj, p.site_apply, p.site_apply,
    ← p.F_union hX (Finset.singleton_subset_iff.mpr hi) hdis,
    ← p.F_union hX (Finset.singleton_subset_iff.mpr hj) hdis.symm, Finset.union_comm]

theorem F_product (hX : AllCuts r X) (a : FullIdx m)
    {S : Finset (Fin d)} (hs : S ⊆ p.G)
    (M : Fin d → Matrix (Fin r) (Fin r) 𝕂)
    (he : ∀ i ∈ S, p.site i (a i) = M i)
    (hc : (↑S : Set (Fin d)).Pairwise (Function.onFun Commute M)) :
    p.F (mix S (pt a) p.w) = S.noncommProd M hc := by
  induction S using Finset.induction_on with
  | empty =>
    have he' : mix ∅ (pt a) p.w = p.w := by funext i; simp [mix]
    rw [he', p.F_base, Finset.noncommProd_empty]
  | @insert i S hi ih =>
    have hi' : i ∈ p.G := hs (Finset.mem_insert_self _ _)
    have hsub := Finset.subset_insert i S
    have hstep := p.F_union hX (Finset.singleton_subset_iff.mpr hi')
      (Finset.disjoint_singleton_left.mpr hi) (pt a)
    rw [Finset.singleton_union] at hstep
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      ← he i (Finset.mem_insert_self _ _), p.site_apply, hstep]
    exact congrArg (_ * ·) (ih (hsub.trans hs) (fun j hj => he j (hsub hj)) _)

theorem readout_congr {a b : FullIdx m}
    (ha : ∀ i ∈ p.P ∪ p.Q, a i = b i) : p.readout a = p.readout b := by
  have hu : p.panel p.w (fun _ : Unit => a) p.v =
      p.panel p.w (fun _ : Unit => b) p.v := by
    ext i j
    simp only [panel, Matrix.of_apply, slice]
    apply congrArg (evalAt X)
    funext k t
    by_cases hk : k ∈ p.P
    · simp [mix, pt, hk, ha k (Finset.mem_union_left _ hk)]
    · simp [mix, hk]
  have hv : p.panel p.w p.u (fun _ : Unit => a) =
      p.panel p.w p.u (fun _ : Unit => b) := by
    ext i j
    simp only [panel, Matrix.of_apply, slice]
    apply congrArg (evalAt X)
    funext k t
    by_cases hk : k ∈ p.Q
    · by_cases hp : k ∈ p.P
      · simp [mix, hp]
      · simp [mix, pt, hk, hp, ha k (Finset.mem_union_right _ hk)]
    · simp [mix, hk]
  ext M
  simp only [readout, LinearMap.coe_mk, AddHom.coe_mk, hu, hv]

/-- Build the functional on the exceptional axes, retaining the matrix product on Kᶜ. -/
theorem separate_readout (hX : AllCuts r X) (hr : 0 < r)
    {E : Finset (Fin d)} (he : E ⊆ p.G)
    (K : Finset (Fin d)) (hK : K = p.P ∪ p.Q ∪ E) :
    ∃ ℓ : Coord m K → Matrix (Fin r) (Fin r) 𝕂 →ₗ[𝕂] 𝕂,
      ∀ a : FullIdx m, X a = ℓ (fun i => a i.val) (p.F (mix Kᶜ (pt a) p.w)) := by
  let extend (x : Coord m K) : FullIdx m := fun i =>
    if hi : i ∈ K then x ⟨i, hi⟩ else p.u ⟨0, hr⟩ i
  refine ⟨fun x => (p.readout (extend x)).comp
    (LinearMap.mulLeft 𝕂 (p.F (mix E (pt (extend x)) p.w))), fun a => ?_⟩
  let b := extend (fun i => a i.val)
  have hb (i) (hi : i ∈ K) : b i = a i := by simp [b, extend, hi]
  have hread : p.readout b = p.readout a :=
    p.readout_congr fun i hi => hb i (by rw [hK]; exact Finset.mem_union_left _ hi)
  have hpt : mix E (pt b) p.w = mix E (pt a) p.w := by
    funext i t
    by_cases hi : i ∈ E
    · simp [mix, pt, hi, hb i (by rw [hK]; exact Finset.mem_union_right _ hi)]
    · simp [mix, hi]
  have hd : Disjoint E Kᶜ :=
    Disjoint.mono_left (show E ⊆ K by rw [hK]; exact Finset.subset_union_right) disjoint_compl_right
  have hfull : p.F (mix (E ∪ Kᶜ) (pt a) p.w) = p.F (pt a) := by
    apply p.F_congr
    intro i hi
    have hn := Finset.mem_compl.mp hi
    have hu : i ∈ E ∪ Kᶜ := by
      by_cases h : i ∈ E
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr (by rw [hK]; exact fun e => h ((Finset.mem_union.mp e).resolve_left hn)))
    simp [mix, hu]
  change X a = p.readout b (p.F (mix E (pt b) p.w) * p.F (mix Kᶜ (pt a) p.w))
  rw [hread, hpt, ← p.F_union hX he hd, hfull, ← p.readout_eval hX]

include p in
theorem presentation (hX : AllCuts r X) (hr : 2 ≤ r) (hm : ∀ i, m i ≤ r) :
    Nonempty (Presentation r X) := by
  have hr' : 0 < r := by omega
  obtain ⟨W, hw, hmem⟩ := p.F_space hX
  have h1 : (1 : Matrix (Fin r) (Fin r) 𝕂) ∈ W := p.F_base ▸ hmem p.w
  have hm' (i) (_ : i ∈ p.G) (a : Fin (m i)) : p.site i a ∈ W := hmem _
  obtain ⟨E, he, hE, hc⟩ :=
    separate_axes hr' p.G p.site (p.site_commute hX hr') W hw h1 hm'
  obtain ⟨B, c0, c, hB, hM⟩ := affine_generators hr' (p.G \ E) p.site hc W hw h1
    (fun i hi => hm' i (Finset.mem_sdiff.mp hi).1)
  let K := p.P ∪ p.Q ∪ E
  have hK : K.Nonempty := (p.P_nonempty hr).mono
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have hk : K.card ≤ 2 * (r - 1) + (r - 1) / 2 := by
    have h₁ := Finset.card_union_le p.P p.Q
    have h₂ := Finset.card_union_le (p.P ∪ p.Q) E
    have h₃ := p.hP
    have h₄ := p.hQ
    unfold K
    omega
  obtain ⟨ℓ, hℓ⟩ := p.separate_readout hX hr' he K rfl
  refine ⟨⟨hr, hr, K, hK, hk, hm, B, hB, c0, c, ℓ, fun a => ?_⟩⟩
  rw [hℓ a]
  apply congrArg (ℓ _)
  have hsub : Kᶜ ⊆ p.G \ E := by
    intro i hi
    simpa [K, G, not_or, and_assoc] using hi
  exact p.F_product hX a (hsub.trans Finset.sdiff_subset) _
    (fun i hi => hM i (hsub hi) (a i)) _

end Pivot

theorem exists_presentation (hX : AllCuts r X) (hr : 2 ≤ r) (hm : ∀ i, m i ≤ r)
    (hmax : ∃ P, (flat P X).rank = r) : Nonempty (Presentation r X) := by
  obtain ⟨P, hP⟩ := hmax
  obtain ⟨p⟩ := exists_pivot (by omega : 0 < r) hP.symm.le
  exact p.presentation hX hr hm

end FlatteningBorderRank
end
end
