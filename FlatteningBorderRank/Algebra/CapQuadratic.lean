module

public import FlatteningBorderRank.Algebra.CapBranchData
public import FlatteningBorderRank.Algebra.CapDifferential
public import FlatteningBorderRank.Algebra.CapAnalytic

/-! # Curvature in the low layers and phase -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

open CapOpt

variable {k d : ℕ} {y : Fin k → ℝ}

theorem cap_injective_nhds (hi : Function.Injective y) :
    ∀ᶠ z in 𝓝 y, Function.Injective z := by
  have hn (i j : Fin k) : ∀ᶠ z in 𝓝 y, z i = z j → i = j := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [((continuous_apply i).sub (continuous_apply j)).continuousAt.eventually_ne
      (sub_ne_zero.mpr (hi.ne he))] with z hz
    exact fun h => (hz (sub_eq_zero.mpr h)).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hn i)] with z hz
  exact fun i j => hz i j

theorem capQ_analytic (d : ℕ) (x : CapVars k) : AnalyticAt ℝ (capQ d k) x := by
  apply ContDiffAt.analyticAt
  unfold capQ
  fun_prop

theorem capQ_grad (d : ℕ) (x u : CapVars k) :
    fderiv ℝ (capQ d k) x u =
      (∑ i, ↑(d.choose i.val) * 2 * x.2.1 i * u.2.1 i) +
        ↑((d-1).choose (k-1)) * 2 * x.2.2 * u.2.2 ∧
    2 * capQ d k u ≤ curv (capQ d k) x u := by
  apply support (capQ_analytic d x)
  filter_upwards with s
  simp only [capQ, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
  apply le_of_eq
  have hh (i : Fin k) :
      ↑(d.choose i.val) * (x.2.1 i + s*u.2.1 i)^2 =
      ↑(d.choose i.val) * x.2.1 i^2 + s * (↑(d.choose i.val) * 2 * x.2.1 i * u.2.1 i) +
      s^2 * (↑(d.choose i.val) * u.2.1 i ^2) := by ring
  simp only [hh, sum_add_distrib]
  ring

theorem capQ_nonneg (d : ℕ) (x : CapVars k) : 0 ≤ capQ d k x := by
  unfold capQ
  positivity

theorem capQ_pos (hk : 2 ≤ k) (hkd : k < d) {x : CapVars k} (hx : x.2 ≠ 0) :
    0 < capQ d k x := by
  have h (i : Fin k) : (0:ℝ) < ↑(d.choose i.val) := by
    exact_mod_cast Nat.choose_pos (show i.val ≤ d by omega)
  have h' : (0:ℝ) < ↑((d-1).choose (k-1)) := by
    exact_mod_cast Nat.choose_pos (show k-1 ≤ d-1 by omega)
  unfold capQ
  by_cases he : x.2.2 = 0
  · have hu : ∃ i, x.2.1 i ≠ 0 := by
      by_contra! h0
      exact hx (Prod.ext (funext h0) he)
    obtain ⟨i,hi⟩ := hu
    apply add_pos_of_pos_of_nonneg _ (by positivity)
    exact sum_pos' (fun _ _ => by positivity)
      ⟨i, mem_univ _, mul_pos (h i) (sq_pos_of_ne_zero hi)⟩
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos h' (sq_pos_of_ne_zero he))

end FlatteningBorderRank.RealExample
end
end
