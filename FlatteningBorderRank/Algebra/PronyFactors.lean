module

public import FlatteningBorderRank.Algebra.PronyChart

/-! # Lifting the moment chart to arbitrary unit factors -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d k : ℕ}

abbrev PronyRep (d k : ℕ) := (Fin k → ℝ) × (Fin k → Fin d → Circle)

def pronyRep (q : Fin d → Circle) (p : PronyData k) : PronyRep d k :=
  (capPowWeight d p.1 p.2,fun j i => q i * capRay (p.2 j))

theorem pronyRep_cont (q : Fin d → Circle) :
    Continuous (pronyRep (k := k) q) := by
  unfold pronyRep capPowWeight
  have := capRay_continuous
  fun_prop

def pronyLocal (q : Fin d → Circle) (r : PronyRep d k) (j : Fin k) (i : Fin d) : Circle :=
  (q i)⁻¹ * r.2 j i

theorem pronyLocal_rep (q : Fin d → Circle) (p : PronyData k) (j : Fin k) (i : Fin d) :
    pronyLocal q (pronyRep q p) j i = capRay (p.2 j) := by
  simp [pronyLocal,pronyRep]

def pronySlope (u : Circle) : ℝ := (u : ℂ).im / (u : ℂ).re

theorem pronySlope_left (x : ℝ) : pronySlope (capRay x) = x := by
  simp [pronySlope,capRay_coe,Complex.div_ofReal_re,Complex.div_ofReal_im]
  have : 0 < √(1+x^2) := by positivity
  field_simp

theorem pronySlope_right (z : Circle) (hz : 0 < (z : ℂ).re) :
    capRay (pronySlope z) = z := by
  have h : √(1+pronySlope z^2) = ((z : ℂ).re)⁻¹ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity),pronySlope]
    have he := dir_unit z
    simp [dir] at he
    field_simp
    nlinarith
  apply Circle.ext
  rw [capRay_coe,h]
  apply Complex.ext <;> simp [Complex.div_ofReal_re,Complex.div_ofReal_im,pronySlope]
  field_simp

def pronyBack (q : Fin d → Circle) (i : Fin d) (r : PronyRep d k) : PronyData k :=
  let x := fun j => pronySlope (pronyLocal q r j i)
  (fun j => r.1 j / √(1 + x j ^ 2) ^ d, x)

theorem pronyBack_rep (q : Fin d → Circle) (i : Fin d) (p : PronyData k) :
    pronyBack q i (pronyRep q p) = p := by
  simp only [pronyBack,pronyLocal_rep,pronySlope_left]
  refine Prod.ext (funext fun j => ?_) rfl
  exact mul_div_cancel_right₀ (p.1 j) (by positivity : (√(1 + p.2 j ^ 2))^d ≠ 0)

theorem pronyRay_pos (x : ℝ) : 0 < (capRay x : ℂ).re := by
  simp [capRay_coe,Complex.div_ofReal_re]
  positivity

theorem pronyBack_cont (q : Fin d → Circle) (i : Fin d) (p : PronyData k) :
    ContinuousAt (pronyBack q i) (pronyRep q p) := by
  have hu (j : Fin k) : ContinuousAt (fun r => pronySlope (pronyLocal q r j i)) (pronyRep q p) := by
    apply ContinuousAt.div
    · unfold pronyLocal; fun_prop
    · unfold pronyLocal; fun_prop
    · simp only [pronyLocal_rep]; exact (pronyRay_pos _).ne'
  unfold pronyBack
  refine ContinuousAt.prodMk ?_ (continuousAt_pi.mpr hu)
  exact continuousAt_pi.mpr fun j =>
    ((continuous_apply j).comp continuous_fst).continuousAt.div
      ((continuousAt_const.add ((hu j).pow 2)).sqrt.pow d) (by positivity)

theorem pronyLand (hkd : k < d) (q : Fin d → Circle) (i : Fin d) (p : PronyData k)
    (hp : ∀ j, p.1 j ≠ 0) (hx : Function.Injective p.2) :
    ∀ᶠ r in 𝓝 (pronyRep q p), weightedSum r.1 r.2 = pronySum q p →
      pronyRep q (pronyBack q i r) = r := by
  have hu : ∀ᶠ r in 𝓝 (pronyRep q p), ∀ j, r.1 j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    exact (show ContinuousAt (fun r : PronyRep d k => r.1 j) (pronyRep q p)
      by fun_prop).eventually_ne (mul_ne_zero (hp j) (pow_ne_zero d
        (by positivity : √(1+p.2 j^2) ≠ 0)))
  have hv : ∀ᶠ r in 𝓝 (pronyRep q p), ∀ j l, 0 < (pronyLocal q r j l : ℂ).re := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro l
    have hc : ContinuousAt (fun r : PronyRep d k => (pronyLocal q r j l : ℂ).re)
        (pronyRep q p) := by unfold pronyLocal; fun_prop
    exact hc.eventually (lt_mem_nhds (by simp only [pronyLocal_rep]; exact pronyRay_pos _))
  have ht : ∀ᶠ r in 𝓝 (pronyRep q p), ∀ l, Function.Injective (fun j => (pronyLocal q r j l)^2) := by
    apply eventually_all.mpr
    intro l
    simp only [Function.Injective]
    apply eventually_all.mpr
    intro u
    apply eventually_all.mpr
    intro v
    by_cases h : u = v
    · exact Eventually.of_forall fun _ _ => h
    have he : (pronyLocal q (pronyRep q p) u l)^2 ≠ (pronyLocal q (pronyRep q p) v l)^2 := by
      simp only [pronyLocal_rep]
      simpa only [one_mul] using (capRay_square 1).ne (hx.ne h)
    have h₁ : ContinuousAt (fun r : PronyRep d k => (pronyLocal q r u l)^2) (pronyRep q p) :=
      by unfold pronyLocal; fun_prop
    have h₂ : ContinuousAt (fun r : PronyRep d k => (pronyLocal q r v l)^2) (pronyRep q p) :=
      by unfold pronyLocal; fun_prop
    have hh := (h₁.tendsto.prodMk_nhds h₂.tendsto).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
      (show ((pronyLocal q (pronyRep q p) u l)^2,(pronyLocal q (pronyRep q p) v l)^2) ∈
        (Set.diagonal Circle)ᶜ from he))
    exact hh.mono fun _ h' he' => (h' he').elim
  filter_upwards [hu,hv,ht] with r hw hpos hi he
  have hs : Symmetric (weightedSum r.1 (pronyLocal q r)) := by
    have h := congrArg (capRotate q⁻¹) he
    rw [capRotate_weighted,pronySum,capRotate_weighted] at h
    simp only [Pi.inv_apply,inv_mul_cancel_left] at h
    unfold pronyLocal
    rw [h]
    exact symmWeighted _ _
  have hl := capDistinct_powers hkd hw hi hs
  apply Prod.ext
  · funext j
    simp only [pronyRep,pronyBack,capPowWeight]
    exact div_mul_cancel₀ _ (by positivity)
  · funext j l
    have hj : pronyLocal q r j i = pronyLocal q r j l := by
      have hsq : (pronyLocal q r j i : ℂ)^2 = (pronyLocal q r j l : ℂ)^2 := by
        rw [← Circle.coe_pow,hl j i l,Circle.coe_pow]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e|e
      · exact Circle.ext e
      have h := congrArg Complex.re e
      rw [Complex.neg_re] at h
      linarith [hpos j i,hpos j l]
    simp only [pronyRep,pronyBack,pronySlope_right _ (hpos j l),hj]
    exact mul_inv_cancel_left _ _

end FlatteningBorderRank.RealExample
