module

public import FlatteningBorderRank.Algebra.CapMoments

/-! # The fourth elementary symmetric sum of the limiting nodes -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset

variable {k : ℕ}

def capElementary (y : Fin k → ℝ) (s : Finset (Fin k)) (r : ℕ) : ℝ :=
  ∑ T ∈ powersetCard r s, ∏ j ∈ T, y j

theorem capElementary_insert (y : Fin k → ℝ) {s : Finset (Fin k)} {i : Fin k} (hi : i ∉ s)
    (r : ℕ) : capElementary y (insert i s) (r+1) =
      capElementary y s (r+1) + y i * capElementary y s r := by
  have hn {T : Finset (Fin k)} (ht : T ∈ powersetCard r s) : i ∉ T :=
    fun h => hi ((mem_powersetCard.mp ht).1 h)
  unfold capElementary
  rw [powersetCard_succ_insert hi, sum_union, sum_image, mul_sum]
  · congr 1
    exact sum_congr rfl fun T ht => prod_insert (hn ht)
  · intro T hT U hU he
    simpa only [erase_insert (hn hT), erase_insert (hn hU)] using congrArg (fun S : Finset (Fin k) =>
      S.erase i) he
  · apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨U,_,rfl⟩ := mem_image.mp ht'
    exact hi ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))

theorem capElementary_four (y : Fin k → ℝ) (s : Finset (Fin k)) :
    let p (a : ℕ) := ∑ j ∈ s, y j ^ a
    let e := capElementary y s
    e 1 = p 1 ∧ e 2 = ((p 1)^2 - p 2)/2 ∧
    e 3 = ((p 1)^3 - 3*p 1*p 2 + 2*p 3)/6 ∧
    e 4 = ((p 1)^4 - 6*(p 1)^2*p 2 + 3*(p 2)^2 + 8*p 1*p 3 - 6*p 4)/24 := by
  induction s using Finset.induction_on with
  | empty =>
    have h (r : ℕ) (hr : 0 < r) : capElementary y ∅ r = 0 := by
      rw [capElementary, powersetCard_eq_empty.mpr (by simpa using hr), sum_empty]
    norm_num [h _ (by decide : 0 < 1), h _ (by decide : 0 < 2),
      h _ (by decide : 0 < 3), h _ (by decide : 0 < 4)]
  | @insert i s hi ih =>
    dsimp only at *
    have h₀ : capElementary y s 0 = 1 := by simp [capElementary]
    rw [capElementary_insert y hi 0, capElementary_insert y hi 1, capElementary_insert y hi 2,
      capElementary_insert y hi 3]
    simp only [h₀, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, sum_insert hi, pow_one]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

theorem capE_elementary (hk : 2 ≤ k) :
    capE k = ∑ T ∈ powersetCard 4 (univ : Finset (Fin k)), ∏ j ∈ T, optNodes k j := by
  have he := (capElementary_four (optNodes k) univ).2.2.2
  simp only [pow_one, optNodes_center hk, optNodes_sq hk] at he
  change capE k = capElementary (optNodes k) univ 4
  rw [he, capE, capFourthSum]
  ring

theorem capE_small (hk : 2 ≤ k) (h : k < 4) : capE k = 0 := by
  rw [capE_elementary hk, powersetCard_eq_empty.mpr (by simpa using h), sum_empty]

end FlatteningBorderRank.RealExample
end
end
