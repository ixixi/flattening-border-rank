module

public import FlatteningBorderRank.Algebra.CapStabilizer

/-! # The optimal tensor orbit, its torus and its symmetric points -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {A : ℝ}
variable {Y : Arr ℝ (format d)}

/-- Squaring forgets exactly the stabilizer when each rotation has
total phase one. -/
theorem capOrbit_eq_iff
    (hs : ∀ q : Fin d → Circle, (∏ i, q i) = 1 →
      (capRotate q Y = Y ↔ ∀ i, q i ^ 2 = 1))
    {q u : Fin d → Circle} (hq : ∏ i, q i = 1) (hu : ∏ i, u i = 1) :
    capRotate q Y = capRotate u Y ↔ ∀ i, q i ^ 2 = u i ^ 2 := by
  have hh : ∏ i, (q/u) i = 1 := by simp only [Pi.div_apply,prod_div_distrib,hq,hu,div_one]
  rw [capRotate_cancel, hs _ hh]
  simp only [Pi.div_apply, div_pow, div_eq_one]

theorem capOrbit_symmetric_iff (hy : Symmetric Y)
    (hs : ∀ q : Fin d → Circle, (∏ i, q i) = 1 →
      (capRotate q Y = Y ↔ ∀ i, q i ^ 2 = 1))
    {q : Fin d → Circle} (hq : ∏ i, q i = 1) :
    Symmetric (capRotate q Y) ↔ ∀ i j, q i ^ 2 = q j ^ 2 := by
  have hh (p : Equiv.Perm (Fin d)) : ∏ i, (q ∘ p) i = 1 :=
    (Equiv.prod_comp p q).trans hq
  constructor
  · intro h i j
    have he := h (Equiv.swap j i)
    rw [capRotate_reorder, hy, capOrbit_eq_iff hs (hh _) hq] at he
    simpa only [Function.comp_apply,Equiv.swap_apply_left] using he j
  · intro h p
    rw [capRotate_reorder,hy,capOrbit_eq_iff hs (hh _) hq]
    exact fun i => h (p i) i

theorem capLift_squares {x : Fin d → Circle} (hx : ∏ i, x i = 1) :
    ∃ q : Fin d → Circle, (∏ i, q i) = 1 ∧ ∀ i, q i ^ 2 = x i := by
  cases d with
  | zero => exact ⟨1, by simp, fun i => Fin.elim0 i⟩
  | succ d =>
    let q := completeLines 1 (fun i : Fin d => lineRoot (x i.succ))
    have hq : ∏ i, q i = 1 := completeLines_prod _ _
    have hs : ∏ i, q i ^ 2 = 1 := by rw [prod_pow, hq, one_pow]
    have hh : (fun i => q i ^ 2) = x := by
      rw [← completeLines_unique (x := fun i => q i ^ 2) hs]
      simpa only [q,completeLines,Fin.cons_succ,lineRoot_sq] using completeLines_unique hx
    exact ⟨q,hq,fun i => congrFun hh i⟩

/-- At order d+1 the last d squared phases are free. The orbit map is
continuous on these coordinates by descent along the compact squaring map. -/
def capOrbitTorus {Y : Arr ℝ (format (d+1))}
    (hs : ∀ q : Fin (d+1) → Circle, (∏ i, q i) = 1 →
      (capRotate q Y = Y ↔ ∀ i, q i ^ 2 = 1))
    (ho : ∀ Z, CapMinimum c k A Z ↔
        ∃ q : Fin (d+1) → Circle, (∏ i, q i) = 1 ∧ Z = capRotate q Y) :
    (Fin d → Circle) ≃ₜ {Z : Arr ℝ (format (d+1)) // CapMinimum c k A Z} := by
  let Q (x : Fin d → Circle) := completeLines 1 (fun i => lineRoot (x i))
  have hQ (x) : ∏ i, Q x i = 1 := completeLines_prod _ _
  let f (x : Fin d → Circle) : {Z : Arr ℝ (format (d+1)) // CapMinimum c k A Z} :=
    ⟨_, (ho _).mpr ⟨_,hQ x,rfl⟩⟩
  let sqr (x : Fin d → Circle) := fun i => x i ^ 2
  have he (u : Fin (d+1) → Circle) (hu : ∏ i, u i = 1) :
      capRotate (Q (sqr (fun i => u i.succ))) Y = capRotate u Y := by
    rw [capOrbit_eq_iff hs (hQ _) hu]
    have hh {p : Fin (d+1) → Circle} (hp : ∏ i, p i = 1) :
        completeLines 1 (fun i : Fin d => p i.succ ^ 2) = fun i => p i ^ 2 :=
      completeLines_unique (x := fun i => p i ^ 2) (by rw [prod_pow,hp,one_pow])
    have he' := hh (hQ (sqr (fun i => u i.succ)))
    have hh' : (fun i => Q (sqr (fun i => u i.succ)) i ^ 2) = (fun i => u i ^ 2) := by
      rw [← he']
      simpa only [Q,sqr,completeLines,Fin.cons_succ,lineRoot_sq] using hh hu
    exact fun i => congrFun hh' i
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have he' := (capOrbit_eq_iff hs (hQ x) (hQ y)).mp (congrArg Subtype.val h)
      funext i
      simpa only [Q,completeLines,Fin.cons_succ,lineRoot_sq] using he' i.succ
    · rintro ⟨Z,hZ⟩
      obtain ⟨u,hu,rfl⟩ := (ho Z).mp hZ
      exact ⟨sqr (fun i => u i.succ), Subtype.ext (he u hu)⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
  have hc : Continuous sqr := continuous_pi fun i => (continuous_apply i).pow _
  have hs' : Function.Surjective sqr :=
    fun x => ⟨fun i => lineRoot (x i), funext fun _ => lineRoot_sq _⟩
  change Continuous f
  apply Continuous.subtype_mk
  rw [(hc.isClosedMap.isQuotientMap hc hs').continuous_iff]
  have hh : ((fun x : Fin d → Circle => capRotate (Q x) Y) ∘ sqr) =
      fun x => capRotate (completeLines 1 x) Y := by
    funext x
    simpa only [Function.comp_apply,completeLines,Fin.cons_succ] using
      he (completeLines 1 x) (completeLines_prod _ _)
  rw [hh]
  exact capRotate_continuous.comp ((completeLines_continuous _).prodMk continuous_const)

/-- The possible common square is a d-th root of unity. -/
theorem capOrbit_card (hd : 0 < d) (hy : Symmetric Y)
    (hs : ∀ q : Fin d → Circle, (∏ i, q i) = 1 →
      (capRotate q Y = Y ↔ ∀ i, q i ^ 2 = 1))
    (ho : ∀ Z, CapMinimum c k A Z ↔
        ∃ q : Fin d → Circle, (∏ i, q i) = 1 ∧ Z = capRotate q Y) :
    Nat.card {Z : Arr ℝ (format d) // CapMinimum c k A Z ∧ Symmetric Z} = d := by
  let i : Fin d := ⟨0,hd⟩
  have hp (z : {z : Circle // z ^ d = 1}) : ∏ _ : Fin d, z.1 = 1 := by simpa using z.2
  choose q hq hsq using fun z => capLift_squares (hp z)
  have hsym z : Symmetric (capRotate (q z) Y) :=
    (capOrbit_symmetric_iff hy hs (hq z)).mpr fun i j => (hsq z i).trans (hsq z j).symm
  let f (z : {z : Circle // z ^ d = 1}) :
      {Z : Arr ℝ (format d) // CapMinimum c k A Z ∧ Symmetric Z} :=
    ⟨_,(ho _).mpr ⟨_,hq z,rfl⟩,hsym z⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have he := (capOrbit_eq_iff hs (hq x) (hq y)).mp (congrArg Subtype.val h) i
      exact Subtype.ext ((hsq x i).symm.trans (he.trans (hsq y i)))
    · rintro ⟨Z,hZ,hS⟩
      obtain ⟨u,hu,rfl⟩ := (ho Z).mp hZ
      have he := (capOrbit_symmetric_iff hy hs hu).mp hS
      have hz : (u i ^ 2)^d = 1 := by
        have hh := prod_congr (s₁ := univ) rfl fun j _ => he i j
        rwa [prod_const,card_univ,Fintype.card_fin,prod_pow,hu,one_pow] at hh
      let z : {z : Circle // z ^ d = 1} := ⟨_,hz⟩
      exact ⟨z, Subtype.ext ((capOrbit_eq_iff hs (hq z) hu).mpr fun j =>
        (hsq z j).trans (he i j))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  exact circle_power_card hd 1

theorem capOrbit_classification (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∀ᶠ A in atTop,
      Nonempty ((Fin (d-1) → Circle) ≃ₜ {Y : Arr ℝ (format d) // CapMinimum c k A Y}) ∧
      Nat.card {Y : Arr ℝ (format d) // CapMinimum c k A Y ∧ Symmetric Y} = d := by
  obtain ⟨B⟩ := capBranch hk hkd
  obtain ⟨z,hz,_⟩ := capFrame (d := d) (k := k) (by omega) (by omega) hc
    (show |(0:ℝ)| ≤ 1 by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,Real.sqrt_one] at hz
  filter_upwards [B.orbit hk hkd hc hz, B.stabilizer hk hkd hc hz] with A ho hs
  refine ⟨?_, capOrbit_card (by omega) ho.2.1 hs ho.2.2⟩
  cases d with
  | zero => omega
  | succ d => exact ⟨capOrbitTorus hs ho.2.2⟩

/-- All optimal tensors and all minimizing representations come from
a single decomposition into signed symmetric powers. -/
theorem capSigned_orbit (hk : 2 ≤ k) (hkd : k < d) (hc : c ≠ 0) :
    ∀ᶠ A in atTop, ∃ (r : Fin k → ℝ) (z : Fin k → Circle),
      let Y := weightedSum r (fun j (_ : Fin d) => z j)
      (∀ j, |r j| ≤ A * ‖c‖) ∧ CapMinimum c k A Y ∧ Symmetric Y ∧
      (∀ q : Fin d → Circle, (∏ i, q i) = 1 →
        (capRotate q Y = Y ↔ ∀ i, q i ^ 2 = 1)) ∧
      (∀ Z, CapMinimum c k A Z ↔
        ∃ q : Fin d → Circle, (∏ i, q i) = 1 ∧ Z = capRotate q Y) ∧
      ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      ∃ (e : Equiv.Perm (Fin k)) (q : Fin d → Circle) (ε : Fin k → Fin d → ℝ),
        (∏ i, q i) = 1 ∧ (∀ j i, |ε j i| = 1) ∧
        (∀ j i, (v (e j) i : ℂ) = (ε j i : ℂ) * ↑(q i * z j)) ∧
        (∀ j, w (e j) * ∏ i, ε j i = r j) ∧ weightedSum w v = capRotate q Y := by
  obtain ⟨B⟩ := capBranch hk hkd
  obtain ⟨z,hz,_⟩ := capFrame (d := d) (k := k) (by omega) (by omega) hc
    (show |(0:ℝ)| ≤ 1 by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,Real.sqrt_one] at hz
  filter_upwards [eventually_gt_atTop 0, B.aligned hk hkd hc, B.orbit hk hkd hc hz,
    B.stabilizer hk hkd hc hz, B.decompositions hk hkd hc hz] with A hA ha ho hs hd
  obtain ⟨w,v,hw,he⟩ := gap_attained d k c hA.le
  obtain ⟨e,u,_,h⟩ := ha w v hw he
  let t := gapScale k A
  let X := B.X (t^2)
  exact ⟨capSigned d c A t (capWeight k t X) X.1, fun j => z * capRay (t*X.1 j),
    fun j => (capSigned_abs hA h j).trans_le (hw (e j)),ho.1,ho.2.1,hs,ho.2.2,hd⟩

end FlatteningBorderRank.RealExample
end
end
