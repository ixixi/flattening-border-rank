module

public import FlatteningBorderRank.Algebra.CapMovingNodes
public import FlatteningBorderRank.Algebra.CapPairUnique
public import FlatteningBorderRank.Algebra.RealCases

/-! # A local family of inequivalent real decompositions with unit factors -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {b x y : Fin k → ℝ}

theorem capRay_square (q : Circle) : Function.Injective (fun u => (q * capRay u)^2) := by
  intro u v he
  simp only [mul_pow, mul_right_inj] at he
  have hz := (pairTest_zero (capRay v) (capRay u)).mpr he
  simp [across, dir, capRay_coe, Complex.div_ofReal_re, Complex.div_ofReal_im] at hz
  have hu : 0 < Real.sqrt (1+u^2) := by positivity
  have hv : 0 < Real.sqrt (1+v^2) := by positivity
  field_simp at hz
  linarith

/-- Weights after changing from affine to unit factors. -/
def capPowWeight (d : ℕ) (b x : Fin k → ℝ) (j : Fin k) : ℝ :=
  b j * Real.sqrt (1 + x j ^ 2) ^ d

theorem capPowWeight_entry (b x : Fin k → ℝ) (a : FullIdx (format d)) :
    weightedSum (capPowWeight d b x) (fun j _ => capRay (x j)) a =
      ∑ j, b j * x j ^ weight a := by
  refine sum_congr rfl fun j _ => ?_
  have h (i : Fin 2) : Real.sqrt (1 + x j ^ 2) * dir (capRay (x j)) i = x j ^ i.val := by
    have hs : 0 < Real.sqrt (1 + x j ^ 2) := by positivity
    fin_cases i <;> simp [dir,capRay_coe,Complex.div_ofReal_re,Complex.div_ofReal_im] <;>
      field_simp
  change b j * _ * _ = _
  rw [mul_assoc]
  congr 1
  convert prod_congr (rfl : (univ : Finset (Fin d)) = univ) (fun i _ => h (a i)) using 1 <;>
    simp [prod_mul_distrib, prod_pow_eq_pow_sum, weight]

/-- The parameter survives every change of order and compensated signs. -/
theorem capNodeMap_parameter (hk : 0 < k) (hd : 0 < d)
    {u v w : Fin k → ℝ} {s t : ℝ} {q : Fin d → Circle}
    (hs : capNodeMap b x u = fun _ => s) (ht : capNodeMap b x y = fun _ => t)
    (hc : CapEquivalent v (fun j i => q i * capRay (u j))
      w (fun j i => q i * capRay (y j))) : s = t := by
  obtain ⟨e,ε,hε,hv,_⟩ := hc
  let i : Fin d := ⟨0,hd⟩
  have hu (j) : u (e j) = y j := by
    apply capRay_square (q i)
    apply Circle.coe_injective
    have ha : (ε j i : ℂ)^2 = 1 := by
      rw [← Complex.ofReal_pow, ← sq_abs, hε, one_pow, Complex.ofReal_one]
    rw [Circle.coe_pow, Circle.coe_pow, hv j i, mul_pow, ha, one_mul]
  let j : Fin k := ⟨0,hk⟩
  change (fun _ : Fin k => s) j = (fun _ : Fin k => t) j
  rw [← hs, ← ht, capNodeMap, capNodeMap, ← Equiv.prod_comp e (fun l => x j - u l)]
  simp only [hu]

/-- Near any such rotated power sum one obtains an interval of representations
of that very tensor. The comparison threshold M may exceed the original
coefficient bound by arbitrarily little. -/
theorem capMovingPowers (hk : 0 < k) (hd : 0 < d) (hdk : d+1 < 2*k)
    (hb : ∀ j, b j ≠ 0) (hx : Function.Injective x) (q : Fin d → Circle)
    {M : ℝ} (hM : ∀ j, |capPowWeight d b x j| < M) :
    ∃ (y : ℝ → Fin k → ℝ) (w : ℝ → Fin k → ℝ) (δ : ℝ),
      0 < δ ∧ AnalyticAt ℝ y 0 ∧ y 0 = x ∧ ContinuousAt w 0 ∧ w 0 = capPowWeight d b x ∧
      ∀ t : ℝ, |t| < δ →
        (∀ j, w t j ≠ 0 ∧ |w t j| < M) ∧ Function.Injective (y t) ∧
        weightedSum (w t) (fun j i => q i * capRay (y t j)) =
          weightedSum (capPowWeight d b x) (fun j i => q i * capRay (x j)) ∧
        ∀ s : ℝ, |s| < δ →
          CapEquivalent (w s) (fun j i => q i * capRay (y s j))
            (w t) (fun j i => q i * capRay (y t j)) → s = t := by
  obtain ⟨y,ha,hy,he⟩ := capMovingNodes hb hx
  let w (t : ℝ) := capPowWeight d (capNodeWeight b x (y t)) (y t)
  have hw : w 0 = capPowWeight d b x := by simp only [w,hy,capNodeWeight_self b hx]
  have hcw : ContinuousAt w 0 := by
    have h₁ := ha.continuousAt
    have h₂ := (capNodeWeight_cont b hx).comp_of_eq h₁ hy
    apply continuousAt_pi.mpr
    intro j
    exact ((continuousAt_pi.mp h₂) j).mul
      (((continuousAt_const.add (((continuousAt_pi.mp h₁) j).pow 2)).sqrt).pow d)
  have hl : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, w t j ≠ 0 ∧ |w t j| < M := by
    apply eventually_all.mpr
    intro j
    have hj := (continuousAt_pi.mp hcw j).tendsto
    rw [hw] at hj
    exact (hj.eventually_ne (mul_ne_zero (hb j)
      (pow_ne_zero d (by positivity)))).and (hj.abs.eventually_lt_const (hM j))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (he.and hl)
  have ht (t : ℝ) (h : |t| < δ) : dist t 0 < δ := by simpa using h
  refine ⟨y,w,δ,hδ,ha,hy,hcw,hw,fun t ht' => ?_⟩
  obtain ⟨⟨htm,hi⟩,htl⟩ := h (ht t ht')
  refine ⟨htl,hi,?_,fun s hs => capNodeMap_parameter hk hd (h (ht s hs)).1.1 htm⟩
  by_cases hn : t = 0
  · rw [hn,hw,hy]
  rw [← capRotate_weighted q _ (fun j _ => capRay (y t j)),
    ← capRotate_weighted q _ (fun j _ => capRay (x j))]
  apply congrArg (capRotate q)
  funext a
  unfold w
  rw [capPowWeight_entry,capPowWeight_entry]
  exact (capNodeMap_moment hn hx hi htm (show weight a + 1 < 2*k by
    have := weight_le a
    omega)).symm

theorem capMovingFactors {q : Fin d → Circle} {y : ℝ → Fin k → ℝ}
    (ha : AnalyticAt ℝ y 0) :
    ContinuousAt (fun t j i => q i * capRay (y t j)) 0 := by
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro i
  exact continuousAt_const.mul (capRay_continuous.continuousAt.comp
    (continuousAt_pi.mp ha.continuousAt j))

end FlatteningBorderRank.RealExample
end
end
