module

public import FlatteningBorderRank.Algebra.TripleShort

/-! # The critical inequality and the exact criterion for a strict leading gap -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Real

variable {x y : ℂ} {t u v a : ℝ}

theorem tripleWide (hx : ‖x‖ ≤ 1) (hu : |u| ≤ 1) (hv : 5 ≤ |v|) :
    2*(tripleS x y u v-2) ≤ tripleCritical * tripleV x y u v ^ 2 := by
  have h₁ : ‖(Circle.exp u : ℂ)-1‖ ≤ 1 := by
    rw [Circle.coe_exp,mul_comm]
    exact (norm_exp_I_mul_ofReal_sub_one_le (x := u)).trans (by simpa using hu)
  have h₂ : ‖(Circle.exp v : ℂ)-1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by simp; norm_num)
  have h : tripleS x y u v ≤ 1+2*‖y‖ := by
    unfold tripleS
    rw [show x * (Circle.exp u : ℂ) + y * (Circle.exp v : ℂ) - (x+y) =
      x * ((Circle.exp u : ℂ)-1)+y*((Circle.exp v : ℂ)-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,mul_comm 2]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hx).trans h₁)
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  have hg : 5*‖y‖-1 ≤ tripleV x y u v := by
    have e := norm_le_norm_sub_add (y*(v:ℂ)) (-(x*(u:ℂ)))
    rw [sub_neg_eq_add,add_comm (y*(v:ℂ)),norm_neg,norm_mul y,norm_mul x,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at e
    unfold tripleV
    linarith only [e,(mul_le_of_le_one_left (abs_nonneg _) hx).trans hu,
      mul_le_mul_of_nonneg_left hv (norm_nonneg y)]
  rcases le_total (5*‖y‖-1) 0 with h'|h'
  · exact le_trans (by linarith) (mul_nonneg tripleCritical_pos.le (sq_nonneg _))
  have hc : (2:ℝ)/15 ≤ tripleCritical := by linarith [tripleCritical_test]
  linarith only [h,pow_le_pow_left₀ h' hg 2,sq_nonneg (5*‖y‖-4),
    mul_le_mul_of_nonneg_right hc (sq_nonneg (tripleV x y u v))]

theorem tripleLong (hf : tripleFeasible x y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : u+v = 2*t) (hp : π < t) :
    2*(tripleS x y (-u) v-2) ≤ tripleCritical * tripleV x y (-u) v ^ 2 := by
  by_cases hl : 21/4 ≤ u*v
  · have hh := tripleS_long hf ht (by linarith [pi_pos])
    have hs := mul_le_mul_of_nonneg_right hl (sq_nonneg (sin t/t))
    rw [← sq_abs (sin t/t)] at hh hs
    have h := sq_nonneg (21*|sin t/t| - 4*tripleV x y (-u) v)
    linarith only [hh,hs,h,mul_le_mul_of_nonneg_right tripleCritical_test.le
      (sq_nonneg (tripleV x y (-u) v))]
  have hs : u ≤ 1 ∨ v ≤ 1 := by
    by_contra! h
    linarith [pi_gt_d4,mul_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr h.2.le)]
  rcases hs with h|h
  · exact tripleWide hf.1 (by rwa [abs_neg,abs_of_nonneg hu])
      (by rw [abs_of_nonneg hv];linarith [pi_gt_d4])
  · have h' := tripleWide hf.2.1 (show |v| ≤ 1 by rwa [abs_of_nonneg hv])
      (show 5 ≤ |-u| by rw [abs_neg, abs_of_nonneg hu];linarith [pi_gt_d4]) (y := x)
    simpa only [tripleS,tripleV,add_comm] using h'

theorem tripleCritical_bound (hf : tripleFeasible x y) (u v : ℝ) :
    2*(tripleS x y u v-2) ≤ tripleCritical * tripleV x y u v ^ 2 := by
  obtain ⟨a,b,p,q,hf,hp,hq,hv,hs⟩ := tripleOrder hf u v
  rw [← hv,← hs]
  have he : p+q = 2*((p+q)/2) := by ring
  rcases le_or_gt ((p+q)/2) π with h|h
  · exact tripleShort hf hp hq he h
  · exact tripleLong hf hp hq he h

theorem tripleH_lt_iff (ha : 0 < a) : tripleH a < 2/a ↔ a < tripleCritical := by
  constructor
  · intro h
    by_contra! h'
    apply h.not_ge
    refine le_csInf ⟨_,0,0,0,0,by simp [tripleFeasible],rfl⟩ ?_
    rintro _ ⟨x,y,u,v,hf,rfl⟩
    have hb := (tripleCritical_bound hf u v).trans
      (mul_le_mul_of_nonneg_right h' (sq_nonneg _))
    field_simp
    linarith only [hb]
  · intro h
    obtain ⟨x,y,u,v,hf,hp,he⟩ := tripleCritical_attained
    apply lt_of_le_of_lt (tripleH_le ha hf u v)
    field_simp
    linarith only [he, mul_lt_mul_of_pos_right h hp]

theorem tripleH_eq_iff (ha : 0 < a) : tripleH a = 2/a ↔ tripleCritical ≤ a := by
  rw [← not_lt, ← tripleH_lt_iff ha,not_lt]
  exact ⟨fun h => h.ge,fun h => le_antisymm (tripleH_bound ha) h⟩

end FlatteningBorderRank.RealExample
