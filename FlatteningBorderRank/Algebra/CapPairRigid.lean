module

public import FlatteningBorderRank.Algebra.CapPairAngle

/-! # Equality in the reduction of two real products to one angle -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Real

variable {d : ℕ} {θ : ℝ}

/-- Equality in the cosine bound forces the same signed angle in every slot. -/
theorem capCos_mean_eq (hd : 3 ≤ d) (hθ : 0 < θ) (hp : d*θ < π) (x : Fin d → ℝ)
    (hx : ∀ i, |x i| ≤ π/2) (he : cos (d*θ) = cos (∑ i, x i))
    (hr : ∏ i, cos (x i) = cos θ ^ d) :
    ∃ t : ℝ, |t| = θ ∧ ∀ i, x i = t := by
  have h₀ : 0 < d := by omega
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by positivity
  have hc (i) : 0 ≤ cos (x i) := cos_nonneg_of_mem_Icc (abs_le.mp (hx i))
  let t := (∑ i, x i) / d
  have ht : |t| ≤ π/2 := by
    rw [show t = _ from rfl, abs_div, abs_of_pos hd₀, div_le_iff₀ hd₀, mul_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ => hx i)
  have hl : θ ≤ |t| := by
    rw [show t = _ from rfl, abs_div, abs_of_pos hd₀, le_div_iff₀' hd₀]
    by_contra! h
    have hh := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hp.le h
    rw [cos_abs, ← he] at hh
    exact lt_irrefl _ hh
  have hle : cos t ≤ cos θ := by
    rw [← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith [pi_pos]) hl
  have hmean : cos θ ≤ (∑ i, cos (x i)) / d := by
    have hs : 0 < ∑ _i : Fin d, (1:ℝ) := by simpa
    have ha := geom_mean_le_arith_mean univ (fun _ => 1) (fun i => cos (x i))
      (fun _ _ => zero_le_one) hs (fun i _ => hc i)
    simp only [rpow_one, one_mul, mul_one, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at ha
    have hn := prod_nonneg (s := univ) (fun i _ => hc i)
    have h := pow_le_pow_left₀ (rpow_nonneg hn _) ha d
    rw [rpow_inv_natCast_pow hn h₀.ne', hr] at h
    by_contra! h'
    exact (pow_lt_pow_left₀ h' (div_nonneg (sum_nonneg fun i _ => hc i) hd₀.le) h₀.ne').not_ge h
  have hw : ∑ _i : Fin d, (d:ℝ)⁻¹ = 1 := by simp [hd₀.ne']
  have heq := strictConcaveOn_cos_Icc.eq_of_map_sum_le (p := x)
    (fun _ _ => inv_pos.mpr hd₀) hw (fun i _ => abs_le.mp (hx i))
    (by
      simp only [smul_eq_mul, ← div_eq_inv_mul, ← sum_div]
      exact hle.trans hmean)
  have ht' : ∀ i, x i = t := by
    intro i
    unfold t
    rw [sum_congr rfl (g := fun _ => x i) (fun j _ => heq (mem_univ j) (mem_univ i))]
    simp [mul_div_cancel_left₀,hd₀.ne']
  refine ⟨t,le_antisymm ?_ hl,ht'⟩
  by_contra! h
  have hlt := cos_lt_cos_of_nonneg_of_le_pi hθ.le (by linarith [pi_pos]) h
  rw [cos_abs] at hlt
  simp only [ht',prod_const,card_univ,Fintype.card_fin] at hr
  exact (pow_lt_pow_left₀ hlt (cos_nonneg_of_mem_Icc (abs_le.mp ht)) h₀.ne').ne hr

/-- The signs correcting negative real parts have product one. -/
theorem capCos_rigid (hd : 3 ≤ d) (hθ : 0 < θ) (hp : d*θ < π) (z : Fin d → Circle)
    (he : cos (d*θ) = (∏ i, (z i : ℂ)).re)
    (hr : ∏ i, (z i : ℂ).re = cos θ ^ d) :
    ∃ (t : ℝ) (ε : Fin d → ℝ), |t| = θ ∧ (∀ i, |ε i| = 1) ∧
      (∏ i, ε i) = 1 ∧ ∀ i, (z i : ℂ) = (ε i : ℂ) * (Circle.exp t : ℂ) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by nlinarith [pi_pos]⟩
  have hn : 0 < ∏ i, (z i : ℂ).re := by rw [hr]; positivity
  let y := fun i => if 0 ≤ (z i : ℂ).re then z i else -z i
  let ε := fun i => if 0 ≤ (z i : ℂ).re then (1:ℝ) else -1
  have hy (i) : (y i : ℂ).re = |(z i : ℂ).re| ∧
      (z i : ℂ) = (ε i : ℂ) * (y i : ℂ) ∧ |ε i| = 1 := by
    dsimp [y,ε]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.mp h)]
  have hε : ∏ i, ε i = 1 := by
    have h := prod_congr (s₁ := univ) (f := fun i => (z i : ℂ).re)
      (g := fun i => ε i * |(z i : ℂ).re|) rfl (fun i _ => by
        rw [← (hy i).1, ← Complex.re_ofReal_mul, ← (hy i).2.1])
    rw [prod_mul_distrib, ← abs_prod, abs_of_pos hn] at h
    exact mul_right_cancel₀ hn.ne' (h.symm.trans (one_mul _).symm)
  let x := fun i => (y i : ℂ).arg
  have hx (i) : |x i| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [(hy i).1]; exact abs_nonneg _)
  have hsum (S : Finset (Fin d)) : Circle.exp (∑ i ∈ S, x i) = ∏ i ∈ S, y i := by
    induction S using Finset.induction_on with
    | empty => simp [Circle.exp_zero]
    | @insert i S hi ih =>
        rw [sum_insert hi, prod_insert hi, Circle.exp_add, ih, show Circle.exp (x i) = _
          from Circle.exp_arg (y i)]
  have ht : cos (d*θ) = cos (∑ i, x i) := by
    rw [← Complex.exp_ofReal_mul_I_re (∑ i, x i), ← Circle.coe_exp, hsum, he]
    simp only [fun i => (hy i).2.1,prod_mul_distrib,← Complex.ofReal_prod,hε,
      Complex.ofReal_one,one_mul]
    exact congrArg Complex.re (map_prod Circle.coeHom y univ).symm
  have hp' : ∏ i, cos (x i) = cos θ ^ d := by
    simp only [x,capCos_arg,fun i => (hy i).1,← abs_prod,abs_of_pos (pow_pos hc d),hr]
  obtain ⟨t,h,h'⟩ := capCos_mean_eq hd hθ hp x hx ht hp'
  refine ⟨t,ε,h,fun i => (hy i).2.2,hε,fun i => ?_⟩
  rw [← h' i, show Circle.exp (x i) = _ from Circle.exp_arg (y i)]
  exact (hy i).2.1

open scoped ComplexConjugate
variable {c : ℂ} {A : ℝ}

/-- Both inequalities in the reduction are sharp. The complex correlation is
positive real and its value is fixed by the minimizing angle. -/
theorem pairSharp (hd : 3 ≤ d) (hc : c ≠ 0) (hA : 0 < A)
    (hθ : 0 < θ) (hp : d*θ < π) (hθg : pairGap d A θ = gap d 2 c A)
    (x y : Fin d → Circle)
    (he : gapError c 2 (weightedSum ![A*‖c‖,-(A*‖c‖)] ![x,y]) = gap d 2 c A) :
    let a := A*‖c‖
    let z := fun i => y i * (x i)⁻¹
    cos (d*θ) = (∏ i, (z i : ℂ)).re ∧ (∏ i, (z i : ℂ).re) = cos θ ^ d ∧
      c * ((a:ℂ) * ((∏ i, (x i : ℂ)) - ∏ i, (y i : ℂ))) =
        ↑(‖c‖ * √(pairPhase d a a θ)) := by
  intro a z
  have ha : 0 < a := mul_pos hA (norm_pos_iff.mpr hc)
  let X := ∏ i, (x i : ℂ)
  let Y := ∏ i, (y i : ℂ)
  let R := ∏ i, (z i : ℂ).re
  let Q := (a:ℂ)*(X-Y)
  have hX : Complex.normSq X = 1 := by simp [X,map_prod]
  have hY : Complex.normSq Y = 1 := by simp [Y,map_prod]
  have hz : (∏ i, (z i : ℂ)).re = (X*conj Y).re := by
    simp only [z,Circle.coe_mul,Circle.coe_inv_eq_conj,prod_mul_distrib,← map_prod]
    exact by rw [Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_re,
      Complex.conj_im,Complex.conj_im]; unfold X Y; ring
  have hxy : SimApprox.sqF (T d c - weightedSum ![a,-a] ![x,y]) =
      SimApprox.sqF (T d c) + (a^2+a^2-2*a*a*R-2*(c*Q).re) := by
    have hr (i) : along (x i) (y i) = (z i : ℂ).re := by
      simp [z,Circle.coe_mul,Complex.mul_re,along,dir]; ring
    rw [pairError]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,hr,Complex.ofReal_neg]
    rw [show (a:ℂ)*X + -(a:ℂ)*Y = Q by unfold Q; ring]
    unfold R
    ring
  obtain ⟨t,ht,hp',htz,hr⟩ := capCos_bound (by omega : 2 ≤ d) z
  have heq : pairPhase d a a t = Complex.normSq Q := by
    rw [pairPhase,htz,hz,show Q = _ from rfl,Complex.normSq_mul,Complex.normSq_ofReal,
      Complex.normSq_sub,hX,hY]
    ring
  have hq : (c*Q).re ≤ ‖c‖ * ‖Q‖ := (Complex.re_le_norm _).trans_eq (norm_mul c Q)
  have h₁ : SimApprox.sqF (T d c) + pairCost d ‖c‖ a a t ≤
      SimApprox.sqF (T d c - weightedSum ![a,-a] ![x,y]) := by
    rw [hxy,pairCost,heq,Complex.normSq_eq_norm_sq,sqrt_sq (norm_nonneg _)]
    change R ≤ _ at hr
    linarith only [hq,mul_le_mul_of_nonneg_left hr (sq_nonneg a)]
  have h₂ : SimApprox.sqF (T d c - weightedSum ![a,-a] ![x,y]) ≤
      SimApprox.sqF (T d c) + pairCost d ‖c‖ a a t := by
    have h := pairGap_upper (by omega : 2 ≤ d) hc hA.le t
    rw [← he,gapError,← pairGap_eq (by omega : 2 ≤ d) hc hA.le ht hp',
      sub_le_sub_iff_right,div_le_div_iff_of_pos_right (Complex.normSq_pos.mpr hc)] at h
    exact h
  have hcost := le_antisymm h₁ h₂
  have htg : pairGap d A t = gap d 2 c A := by
    rw [← pairGap_eq (by omega) hc hA.le ht hp',← he,gapError]
    exact congrArg (fun s => s / Complex.normSq c - binTail d 2) hcost
  have hte := pairRoot_unique hd hA ht hp' hθ.le hp.le
    (pairGap_root hd hc hA htg) (pairGap_root hd hc hA hθg)
  subst t
  rw [hxy,pairCost,heq,Complex.normSq_eq_norm_sq,sqrt_sq (norm_nonneg _)] at hcost
  change R ≤ _ at hr
  have hr' : R = cos θ ^ d := by
    apply le_antisymm hr
    by_contra! hlt
    linarith only [hcost,hq,mul_lt_mul_of_pos_left hlt (sq_pos_of_pos ha)]
  have hcq : (c*Q).re = ‖c‖ * ‖Q‖ := by rw [hr'] at hcost; linarith only [hcost]
  have hi : (c*Q).im = 0 := Complex.abs_re_eq_norm.mp (by
    rw [hcq,norm_mul c Q,abs_of_nonneg (by positivity)])
  refine ⟨htz,hr',?_⟩
  rw [heq,Complex.normSq_eq_norm_sq,sqrt_sq (norm_nonneg _)]
  exact Complex.ext hcq hi

end FlatteningBorderRank.RealExample
end
end
