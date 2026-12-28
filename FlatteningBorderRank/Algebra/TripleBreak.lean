module

public import FlatteningBorderRank.Algebra.TripleDecompose
public import FlatteningBorderRank.Algebra.TriplePenalty
public import FlatteningBorderRank.Algebra.TripleWitness
public import FlatteningBorderRank.Algebra.GapBudget
public import FlatteningBorderRank.Algebra.CapUniform

/-! # A strict gap and exclusion of every symmetric minimizing tensor -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d : ℕ} {c : ℂ} {A s : ℝ} {Y : Arr ℝ (format d)}

theorem tripleGap_diff (hd : 0 < d) (hc : c ≠ 0) (hA : 0 < A) :
    symGap d 3 c A - gap d 3 c A = A^2 * (tripleSymMin d A - tripleMin d A) := by
  obtain ⟨h₁,h₂⟩ := gap_amplitude hd one_ne_zero hc hA.le 3
  rw [h₁,h₂,tripleSymMin,tripleMin]
  field_simp
  ring

theorem gap_three_break (hd : 18 ≤ d) (hc : c ≠ 0) (hA : 0 < A) (hb : A ≤ 13/10) :
    A^2/100 < symGap d 3 c A - gap d 3 c A := by
  rw [tripleGap_diff (by omega) hc hA,div_eq_mul_one_div]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  linarith [tripleMin_finite hd hA,tripleSymMin_finite hd hA hb]

theorem tripleCorr_eq {w : Fin 3 → ℝ} {v : Fin 3 → Fin d → Circle}
    {r : Fin 3 → ℝ} {u : Fin 3 → Fin d → Circle}
    (he : weightedSum w v = weightedSum r u) :
    (∑ j, w j*(∏ i, (v j i : ℂ)).re) = ∑ j, r j*(∏ i, (u j i : ℂ)).re := by
  have h (w : Fin 3 → ℝ) (v : Fin 3 → Fin d → Circle) :
      ∑ a, T d 1 a * weightedSum w v a = ∑ j, w j * (∏ i, (v j i : ℂ)).re := by
    simp only [weightedSum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← one_mul (∏ i, (v j i : ℂ)), ← capCorr_target]
    simp only [capCorr, capAtom, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← h,← h,he]

theorem tripleSymmetric_cost (hd : 6 ≤ d) (hA : 0 < A) (hs : 0 ≤ s) (hAs : A*s ≤ 1)
    {w : Fin 3 → ℝ} {v : Fin 3 → Fin d → Circle}
    (hw : ∀ t, w t ≠ 0) (hb : ∀ t, |w t| ≤ 1) (hy : Symmetric (weightedSum w v)) :
    tripleSymMin d A ≤ tripleCost A w v ∨ 2*s - s^2 ≤ tripleCost A w v := by
  rcases tripleDecompose hd hw hb hy with hp|⟨a,b,x,y,hb',he⟩
  · left
    obtain ⟨u,r,hr⟩ := capPower_signs (by omega : 0 < d) w v hp
    have h : ∀ j, |r j| ≤ 1 := by
      intro j
      simpa using hr.symm.bound (c := 1) (A := 1) (fun j => by simpa using hb j) j
    refine (tripleSymMin_le (by omega : 0 < d) hA r u h).trans_eq ?_
    rw [tripleCost,tripleCost,hr.sum,tripleCorr_eq hr.sum]
  right
  let X := capAtom (fun _ : Fin d => x)
  let Z := capAtom (fun _ : Fin d => y)
  let p := √(sqF (weightedSum w v))
  have ht : |a| ≤ p + |b| := by
    rw [← tripleAtom a (fun _ : Fin d => x), ← abs_neg b, ← tripleAtom (-b) (fun _ : Fin d => y)]
    have h := tripleTriangle (weightedSum w v) ((-b) • Z)
    rw [show weightedSum w v + (-b) • Z = a • X by rw [he]; unfold X Z; module] at h
    exact h
  let u : Fin 3 → Fin d → Circle := fun j _ => (![x,y,x] : Fin 3 → Circle) j
  have hu : weightedSum w v = weightedSum ![a,b,0] u := by
    rw [he]
    funext i
    simp [weightedSum,capAtom,u,Fin.sum_univ_succ]
  let R := ∑ j, w j*(∏ i, (v j i : ℂ)).re
  have h₁ : R ≤ |a| + |b| := by
    unfold R
    rw [tripleCorr_eq hu]
    simpa [Fin.sum_univ_succ] using tripleCorr ![a,b,0] u
  have h₂ : R ≤ 3 := (tripleCorr w v).trans (by
    simpa using sum_le_sum (s := univ) fun j _ => hb j)
  have h₃ : 2*s ≤ 2/A := by rw [le_div_iff₀ hA]; linarith
  have h₄ : p^2 = sqF (weightedSum w v) := sq_sqrt (sqF_nonneg _)
  change _ ≤ sqF (weightedSum w v) + 2/A*(3-R)
  nlinarith only [sq_nonneg (p-s), h₄,mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr h₂),
    mul_le_mul_of_nonneg_left (show R ≤ p+2 by linarith) hs]

theorem tripleAsymmetric (hd : 6 ≤ d) (hc : c ≠ 0) (hA : 0 < A)
    (hs : 0 ≤ s) (hAs : A*s ≤ 1) (h₁ : tripleMin d A < tripleSymMin d A)
    (h₂ : tripleMin d A < 2*s - s^2) (hm : CapMinimum c 3 A Y) : ¬ Symmetric Y := by
  intro hy
  have hd' : 0 < d := by omega
  obtain ⟨r,hr⟩ := capChange_exists hd' hc one_ne_zero
  obtain ⟨⟨w,v,hw,he⟩,hh⟩ := hm.change hd' hc one_ne_zero hA.le hr
  rw [he] at hh
  let u := fun j => w j/A
  have hu (j) : |u j| ≤ 1 := by
    unfold u; rw [abs_div,abs_of_pos hA,div_le_iff₀ hA]; simpa using hw j
  have hn (j) : u j ≠ 0 := by
    have hl := gap_weight_lower (by omega : 3 ≤ d) one_ne_zero hw hh j
    have hp : 0 < min A 1 * ‖(1:ℂ)‖ := by simpa using lt_min hA one_pos
    exact div_ne_zero (abs_pos.mp (hp.trans_le hl)) hA.ne'
  have hv : Symmetric (weightedSum u v) := by
    have ht : weightedSum u v = A⁻¹ • (weightedSum w v) := by
      funext a
      simp [weightedSum,u,div_eq_inv_mul,mul_sum,mul_assoc]
    intro p
    rw [ht,← he]
    have hs' (x : ℝ) (Z : Arr ℝ (format d)) : reorder p (x • Z) = x • reorder p Z := rfl
    rw [hs',hs',capRotate_reorder,hy p]
    rfl
  have hc' : tripleCost A u v = tripleMin d A := by
    simp only [← tripleCost_gap hd' hA,u,mul_div_cancel₀ _ hA.ne',hh,tripleMin]
  rcases tripleSymmetric_cost hd hA hs hAs hn hu hv with h|h <;> linarith

theorem gap_three_asymmetric (hd : 18 ≤ d) (hc : c ≠ 0) (hA : 0 < A) (hb : A ≤ 13/10)
    (hm : CapMinimum c 3 A Y) : ¬ Symmetric Y := by
  have h := tripleMin_finite hd hA
  exact tripleAsymmetric (by omega) hc hA (by norm_num : (0:ℝ) ≤ 10/13) (by linarith)
    (by linarith [tripleSymMin_finite hd hA hb]) (by linarith) hm

def tripleThreshold (d : ℕ) := sInf {A : ℝ | 0 < A ∧ gap d 3 1 A = symGap d 3 1 A}

theorem tripleThreshold_min (hd : 18 ≤ d) :
    13/10 < tripleThreshold d ∧
    IsLeast {A : ℝ | 0 < A ∧ gap d 3 1 A = symGap d 3 1 A} (tripleThreshold d) := by
  let S := {A : ℝ | 0 < A ∧ gap d 3 1 A = symGap d 3 1 A}
  have hs : S.Nonempty := by
    obtain ⟨a,ha,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (gap_eq_symGap (by decide : 2 ≤ 3) (by omega : 3 < d) one_ne_zero)).exists
    exact ⟨a,ha,he⟩
  have hl (a : ℝ) (ha : a ∈ S) : 13/10 < a := by
    by_contra! h
    have hh := gap_three_break hd one_ne_zero ha.1 h
    linarith [ha.2,sq_nonneg a]
  have hc : IsClosed S := by
    have he : S = Set.Ici (13/10) ∩ {a | gap d 3 1 a = symGap d 3 1 a} := by
      ext a
      exact ⟨fun h => ⟨(hl a h).le,h.2⟩,fun h => ⟨lt_of_lt_of_le (by norm_num) h.1,h.2⟩⟩
    rw [he]
    have hu : Set.Ici (13/10:ℝ) ⊆ Set.Ici 0 := Set.Ici_subset_Ici.mpr (by norm_num)
    exact (((gap_continuous d 3 1).mono hu).prodMk ((symGap_continuous d 3 1).mono hu)).preimage_isClosed_of_isClosed isClosed_Ici isClosed_diagonal
  have hb : BddBelow S := ⟨0,fun _ h => h.1.le⟩
  have h := hc.csInf_mem hs hb
  exact ⟨hl _ h,h,fun a ha => csInf_le hb ha⟩

end FlatteningBorderRank.RealExample
