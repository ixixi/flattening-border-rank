module

public import FlatteningBorderRank.Algebra.CapTorus

/-! # Uniqueness of each capped representation up to signs and order -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {A : ℝ}
  {w r : Fin k → ℝ} {v p : Fin k → Fin d → Circle}

/-- Permuting the terms and transferring a factor sign to its coefficient
are the only changes allowed by this relation. -/
def CapEquivalent (w : Fin k → ℝ) (v : Fin k → Fin d → Circle)
    (r : Fin k → ℝ) (p : Fin k → Fin d → Circle) : Prop :=
  ∃ (e : Equiv.Perm (Fin k)) (ε : Fin k → Fin d → ℝ),
    (∀ j i, |ε j i| = 1) ∧
    (∀ j i, (v (e j) i : ℂ) = (ε j i : ℂ) * (p j i : ℂ)) ∧
    (∀ j, w (e j) * ∏ i, ε j i = r j)

theorem CapEquivalent.sum (h : CapEquivalent w v r p) :
    weightedSum w v = weightedSum r p := by
  obtain ⟨e,ε,_,hv,hw⟩ := h
  funext a
  simp only [weightedSum]
  rw [← Equiv.sum_comp e (fun j => w j * ∏ i, dir (v j i) (a i))]
  refine sum_congr rfl fun j _ => ?_
  have he i : dir (v (e j) i) (a i) = ε j i * dir (p j i) (a i) := by
    simp [dir,hv,Complex.mul_re,Complex.mul_im,mul_ite]
  simp only [he, prod_mul_distrib, ← mul_assoc, hw]

theorem CapEquivalent.bound (h : CapEquivalent w v r p) (hr : ∀ j, |r j| ≤ A * ‖c‖) :
    ∀ j, |w j| ≤ A * ‖c‖ := by
  obtain ⟨e,ε,hε,_,hw⟩ := h
  intro j
  obtain ⟨a,rfl⟩ := e.surjective j
  simpa only [← hw, abs_mul, abs_prod,hε,prod_const_one,mul_one] using hr a

theorem CapEquivalent.symm (h : CapEquivalent w v r p) : CapEquivalent r p w v := by
  obtain ⟨e,ε,hε,hv,hw⟩ := h
  have hs (j i) : ε j i * ε j i = 1 := by rw [← sq,← sq_abs,hε,one_pow]
  refine ⟨e.symm,fun j i => ε (e.symm j) i,fun j i => hε _ _,?_,?_⟩
  · intro j i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [e.symm_apply_apply, hv, ← mul_assoc, ← Complex.ofReal_mul, hs,
      Complex.ofReal_one,one_mul]
  · intro j
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [e.symm_apply_apply, ← hw, mul_assoc, ← prod_mul_distrib,hs,prod_const_one,mul_one]

theorem CapEquivalent.trans {w' : Fin k → ℝ} {v' : Fin k → Fin d → Circle}
    (h : CapEquivalent w v r p) (h' : CapEquivalent r p w' v') : CapEquivalent w v w' v' := by
  obtain ⟨e,ε,hε,hv,hw⟩ := h
  obtain ⟨f,δ,hδ,hp,hr⟩ := h'
  refine ⟨f.trans e,fun j i => ε (f j) i * δ j i,?_,?_,?_⟩
  · simp only [abs_mul,hε,hδ,one_mul,implies_true]
  · intro j i
    simp only [Equiv.trans_apply,hv,hp,Complex.ofReal_mul,mul_assoc]
  · intro j
    simp only [Equiv.trans_apply,prod_mul_distrib,← mul_assoc,hw,hr]

theorem capEquivalent_sign {q u : Fin d → Circle} (hq : ∏ i, q i = 1)
    (hu : ∏ i, u i = 1) (he : ∀ i, q i ^ 2 = u i ^ 2) (z : Fin k → Circle) :
    CapEquivalent w (fun j i => q i * z j) w (fun j i => u i * z j) := by
  have h (i : Fin d) : ∃ a : ℝ, |a| = 1 ∧ (q i : ℂ) = (a : ℂ) * (u i : ℂ) := by
    have hsq : (q i : ℂ)^2 = (u i : ℂ)^2 := by rw [← Circle.coe_pow,he,Circle.coe_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
    · exact ⟨1, by simp, by simp [h']⟩
    · exact ⟨-1, by simp, by simp [h']⟩
  choose ε hε hq' using h
  have h1 : (∏ i, (q i : ℂ)) = 1 := (map_prod Circle.coeHom q univ).symm.trans
    (by rw [hq,map_one])
  have h2 : (∏ i, (u i : ℂ)) = 1 := (map_prod Circle.coeHom u univ).symm.trans
    (by rw [hu,map_one])
  simp only [hq',prod_mul_distrib,h2,mul_one,← Complex.ofReal_prod,Complex.ofReal_eq_one] at h1
  exact ⟨Equiv.refl _,fun _ => ε,fun _ => hε,by simp [hq',mul_assoc],by simp [h1]⟩

/-- A tensor at the center of a single orbit of optimal representations.
The signs of its factors may be absorbed in their real coefficients. -/
structure CapModel (c : ℂ) (A : ℝ) (d : ℕ) (r : Fin k → ℝ) (z : Fin k → Circle) :
    Prop where
  bound : ∀ j, |r j| ≤ A * ‖c‖
  minimum : CapMinimum c k A (weightedSum r (fun j (_ : Fin d) => z j))
  stabilizer : ∀ q : Fin d → Circle, (∏ i, q i) = 1 →
    (capRotate q (weightedSum r (fun j _ => z j)) = weightedSum r (fun j _ => z j) ↔
      ∀ i, q i ^ 2 = 1)
  forward : ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle), (∀ j, |w j| ≤ A * ‖c‖) →
    gapError c k (weightedSum w v) = gap d k c A →
    ∃ q : Fin d → Circle, (∏ i, q i) = 1 ∧ CapEquivalent w v r (fun j i => q i * z j)

variable {z : Fin k → Circle}

theorem CapModel.representations (h : CapModel c A d r z)
    (w : Fin k → ℝ) (v : Fin k → Fin d → Circle) :
    ((∀ j, |w j| ≤ A * ‖c‖) ∧ gapError c k (weightedSum w v) = gap d k c A) ↔
      ∃ q : Fin d → Circle, (∏ i, q i) = 1 ∧ CapEquivalent w v r (fun j i => q i * z j) := by
  refine ⟨fun hw => h.forward w v hw.1 hw.2, ?_⟩
  rintro ⟨q,hq,he⟩
  refine ⟨he.bound h.bound,?_⟩
  rw [he.sum, ← capRotate_weighted q r (fun j _ => z j)]
  exact (h.minimum.rotate q hq).2

theorem CapModel.tensors (h : CapModel c A d r z) (Y : Arr ℝ (format d)) :
    CapMinimum c k A Y ↔ ∃ q : Fin d → Circle, (∏ i, q i) = 1 ∧
      Y = capRotate q (weightedSum r (fun j _ => z j)) := by
  constructor
  · rintro ⟨⟨w,v,hw,rfl⟩,he⟩
    obtain ⟨q,hq,hv⟩ := h.forward w v hw he
    exact ⟨q,hq,hv.sum.trans (capRotate_weighted q r (fun j _ => z j)).symm⟩
  · rintro ⟨q,hq,rfl⟩
    exact h.minimum.rotate q hq

/-- For a fixed minimizing tensor the rotation ambiguity reduces to signs,
so its feasible k-term decomposition is unique modulo signs and order. -/
theorem CapModel.unique (h : CapModel c A d r z)
    {w' : Fin k → ℝ} {v' : Fin k → Fin d → Circle}
    (hw : ∀ j, |w j| ≤ A * ‖c‖) (hw' : ∀ j, |w' j| ≤ A * ‖c‖)
    (he : gapError c k (weightedSum w v) = gap d k c A)
    (he' : weightedSum w v = weightedSum w' v') :
    CapEquivalent w v w' v' := by
  obtain ⟨q,hq,hv⟩ := h.forward w v hw he
  obtain ⟨u,hu,hv'⟩ := h.forward w' v' hw' (by rwa [← he'])
  have heq := hv.sum.symm.trans (he'.trans hv'.sum)
  rw [← capRotate_weighted q r (fun j _ => z j),
    ← capRotate_weighted u r (fun j _ => z j)] at heq
  exact hv.trans ((capEquivalent_sign hq hu ((capOrbit_eq_iff h.stabilizer hq hu).mp heq) z).trans
    hv'.symm)

theorem CapModel.classification (h : CapModel c A d r z) (hd : 0 < d) :
    Nonempty ((Fin (d-1) → Circle) ≃ₜ {Y : Arr ℝ (format d) // CapMinimum c k A Y}) ∧
    Nat.card {Y : Arr ℝ (format d) // CapMinimum c k A Y ∧ Symmetric Y} = d := by
  refine ⟨?_, capOrbit_card hd (symmWeighted _ _) h.stabilizer h.tensors⟩
  cases d with
  | zero => omega
  | succ d => exact ⟨capOrbitTorus h.stabilizer h.tensors⟩

theorem capRotate_smul (q : Fin d → Circle) (a : ℝ) (Y : Arr ℝ (format d)) :
    capRotate q (a • Y) = a • capRotate q Y := by
  funext i
  simp only [capRotate,rot,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem CapBranch.reference_change (B : CapBranch d k) (c : ℂ) (A : ℝ) (z z₀ : Circle) :
    B.reference c A z =
      ‖c‖ • capRotate (fun _ => z/z₀) (B.reference 1 A z₀) := by
  funext i
  simp only [CapBranch.reference,capReference,capRotate_weighted,weightedSum,Pi.smul_apply,
    smul_eq_mul,capSigned,← mul_assoc,div_mul_cancel,norm_one,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Once the sign stabilizer is known for a single reference, every
change of phase and nonzero amplitude has exactly the same stabilizer. -/
theorem CapBranch.stabilizer_uniform (B : CapBranch d k) (hk : 2 ≤ k) (hkd : k < d) :
    ∀ᶠ A in atTop, ∀ c : ℂ, c ≠ 0 → ∀ (z : Circle) (q : Fin d → Circle),
      (∏ i, q i) = 1 →
      (capRotate q (B.reference c A z) = B.reference c A z ↔ ∀ i, q i ^ 2 = 1) := by
  obtain ⟨z₀,hz₀,_⟩ := capFrame (d := d) (k := k) (by omega) (by omega)
    (one_ne_zero : (1 : ℂ) ≠ 0) (show |(0:ℝ)| ≤ 1 by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,Real.sqrt_one] at hz₀
  filter_upwards [B.stabilizer hk hkd one_ne_zero hz₀] with A hs c hc z q hq
  refine ⟨?_,fun h => capRotate_sign hq h _⟩
  intro he
  let a := fun _ : Fin d => z/z₀
  rw [B.reference_change c A z z₀, capRotate_smul, ← capRotate_mul, mul_comm q,
    capRotate_mul] at he
  apply (hs q hq).mp
  have hh : capRotate a (capRotate q (B.reference 1 A z₀)) =
      capRotate a (B.reference 1 A z₀) := by
    funext i
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hc) (congrFun he i)
  exact rot_inj (fun i => Circle.norm_coe ((a i)⁻¹)) hh

theorem CapBranch.model_of_aligned (B : CapBranch d k) (hc : c ≠ 0) (hA : 0 < A)
    {z : Circle} (hz : gapPhase c (fun _ : Fin d => z) (k-1) = 1)
    (hs : ∀ q : Fin d → Circle, (∏ i, q i) = 1 →
      (capRotate q (B.reference c A z) = B.reference c A z ↔ ∀ i, q i ^ 2 = 1))
    (ha : ∀ (w : Fin k → ℝ) (v : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ A * ‖c‖) → gapError c k (weightedSum w v) = gap d k c A →
      ∃ (e : Equiv.Perm (Fin k)) (u : Fin d → Circle), gapPhase c u (k-1) = 1 ∧
        CapAligned c A (gapScale k A) w v e u
          (capWeight k (gapScale k A) (B.X ((gapScale k A)^2))) (B.X ((gapScale k A)^2)).1) :
    let t := gapScale k A
    let X := B.X (t^2)
    CapModel c A d (capSigned d c A t (capWeight k t X) X.1) (fun j => z * capRay (t*X.1 j)) := by
  intro t X
  obtain ⟨w,v,hw,he⟩ := gap_attained d k c hA.le
  obtain ⟨e,u,hu,h⟩ := ha w v hw he
  refine ⟨fun j => (capSigned_abs hA h j).trans_le (hw (e j)),?_,hs,?_⟩
  · let q i := u i/z
    have hq : ∏ i, q i = 1 := capPhase_prod hc hu hz
    have hm : CapMinimum c k A (weightedSum w v) := ⟨⟨w,v,hw,rfl⟩,he⟩
    have hi : (∏ i, (q⁻¹) i) = 1 := by simp [prod_inv_distrib,hq]
    have hr := hm.rotate q⁻¹ hi
    rw [h.reference hc hA z,← capRotate_mul,show q⁻¹ * (fun i => u i/z) = 1 from
      inv_mul_cancel q,capRotate_one] at hr
    exact hr
  · intro w' v' hw' he'
    obtain ⟨e',u',hu',h'⟩ := ha w' v' hw' he'
    obtain ⟨ε,hε,hv,hr⟩ := h'.signs hc hA
    refine ⟨fun i => u' i/z,capPhase_prod hc hu' hz,e',ε,hε,?_,hr⟩
    intro j i
    dsimp only
    rw [← mul_assoc,div_mul_cancel]
    exact hv j i

end FlatteningBorderRank.RealExample
end
end
