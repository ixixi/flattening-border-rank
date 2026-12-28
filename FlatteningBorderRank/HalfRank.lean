module

public import FlatteningBorderRank.Interpolation.Reduced
public import FlatteningBorderRank.SiteBranches
public import FlatteningBorderRank.HalfOrder

/-! # A common half-size ordinary rank bound from all flattenings -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank

open SimApprox Module

variable {𝕂 : Type} [Field 𝕂] {d r l k a b n : ℕ} {m : Fin d → ℕ}
  {S : Finset (Fin d)}

/-- A superadditive allowance for fixed components and conjugate pairs. -/
def Charge (k r : ℕ) (C : ℕ → ℕ) : Prop :=
  (∀ i j, C i + C j ≤ C (i+j)) ∧
  (∀ s, 0 < s → count (k-1) s ≤ C s) ∧
  (∀ s, 0 < s → s+s ≤ r → (2*s-1) * count (k-1) s ≤ C (s+s))

theorem Charge.full (hk : 2 ≤ k) (r : ℕ) : Charge k r (budget k) :=
  ⟨budget_superadd hk, fun _ hs => by rw [budget_pos hs]; exact direction_le_count hk hs,
    fun s _ _ => (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans (direction_pair_cost hk s)⟩

theorem Charge.directions (hk : 3 ≤ k) (ht : r ≤ k+1) (he : k = 3 → r ≤ 3) :
    Charge k r (budget (k-1)) :=
  ⟨budget_superadd (by omega), fun _ hs => (budget_pos hs).symm.le,
    fun _ hs _ => pair_directions hs (by omega) (by omega) (by omega)⟩

theorem Charge.scaled (hk : 3 ≤ k) (ht : r ≤ k+2) :
    Charge k r (fun s => 3 * budget (k-1) s / 2) := by
  refine ⟨scaled_budget_superadd (by omega), ?_,
    fun _ hs _ => pair_directions_scaled hs (by omega) (by omega)⟩
  intro s hs
  dsimp only
  rw [budget_pos hs]
  omega

/-- The field-specific step of the argument. -/
def InterpolateBy (𝕂 : Type) [Field 𝕂] (d l : ℕ) : Prop :=
  ∀ {r k : ℕ} {m : Fin d → ℕ} {X : Arr 𝕂 m} (q : Presentation r X k),
    (∀ i, m i ≤ l) → ∀ C, Charge k r C →
    RankLE (l ^ (q.K.card-1) * (q.Kᶜ.card+1) * C r) X

namespace SiteSystem

/-- Uniform allowance for every system with space dimension at most k. -/
def Fits (𝕂 : Type) [Field 𝕂] (m : Fin d → ℕ) (S : Finset (Fin d))
    (r l k n : ℕ) : Prop :=
  ∀ p : SiteSystem 𝕂 m S r, finrank 𝕂 p.W ≤ k →
    RankLE (l ^ (S.card-1) * (Sᶜ.card+1) * n) p.value

variable (hr : 2 ≤ r) (hs : S.Nonempty) (hc : S.card ≤ 2*(r-1))
  (hm : ∀ i, m i ≤ r) (hl : ∀ i, m i ≤ l) (leaf : InterpolateBy 𝕂 d l)
include hr hs hc hm hl leaf

theorem fits_full (hk : 0 < k) (hkr : k ≤ r) :
    Fits 𝕂 m S r l k (count k r) := by
  intro p h
  apply p.ordinaryAt hr hk hkr h hs hc hm hl
  intro j X q
  rw [← budget_pos (by omega : 0 < r)]
  exact leaf q hl _ (Charge.full q.hk _)

/-- The cost at an internal node is bounded by the larger of the
commuting cost and the sum of the two asymmetric child costs. -/
theorem fits_step (hk : 3 ≤ k) {C : ℕ → ℕ} (hC : Charge k r C)
    (u : Fits 𝕂 m S r l (k-1) a) (v : Fits 𝕂 m S r l (k-2) b)
    (hn : C r ≤ n) (hn' : a+b ≤ n) :
    Fits 𝕂 m S r l k n := by
  intro p h
  by_cases ht : ∀ i ∈ Sᶜ, ∀ b c, Commute (p.M i b) (p.M i c)
  · obtain ⟨q,hq⟩ := p.commuting hr (by omega) h hs hc hm ht
    simpa only [hq] using (leaf q hl C hC).mono (Nat.mul_le_mul_left _ hn)
  push Not at ht
  obtain ⟨i,hi,b,c,hbc⟩ := ht
  obtain ⟨x,y,he,hx,hy⟩ := p.split_two i hi b c hbc
  rw [he]
  apply ((u x (by omega)).add (v y (by omega))).mono
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ hn'

/-- The weaker estimate at distance two also handles the penultimate
level for r = 4. -/
theorem fits_scaled (hk : 3 ≤ k) (hkr : k ≤ r) (ht : r ≤ k+2) :
    Fits 𝕂 m S r l k (3 * count (k-1) r / 2) := by
  apply fits_step hr hs hc hm hl leaf hk (Charge.scaled hk ht)
    (fits_full hr hs hc hm hl leaf (by omega) (by omega))
    (fits_full hr hs hc hm hl leaf (by omega) (by omega))
  · rw [budget_pos (by omega : 0 < r)]
  · have h := count_variable_double (k := k-2) (s := r) (by omega) (by omega)
    rw [show k-2+1 = k-1 by omega] at h
    omega

/-- Three scalar children at r = 3. For r ≥ 4 the first two levels
use two children of distinct dimensions. -/
theorem fits_half (hr' : 3 ≤ r) :
    Fits 𝕂 m S r l r (count (r-1) r) := by
  by_cases h3 : r = 3
  · subst r
    intro p h
    by_cases ht : ∀ i ∈ Sᶜ, ∀ b c, Commute (p.M i b) (p.M i c)
    · obtain ⟨q,hq⟩ := p.commuting hr (by omega) h hs hc hm ht
      simpa only [hq, budget_pos (by decide : 0 < 3)] using
        leaf q hl _ (Charge.directions (by decide) (by decide) (by decide))
    push Not at ht
    obtain ⟨i,hi,b,c,hbc⟩ := ht
    obtain ⟨x,y,z,he,hx,hy,hz⟩ := p.split_three i hi b c hbc
    rw [he]
    have h1 : Fits 𝕂 m S 3 l 1 (count 1 3) :=
      fits_full hr hs hc hm hl leaf (by decide) (by decide)
    apply (((h1 x (by omega)).add (h1 y (by omega))).add (h1 z (by omega))).mono
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by decide)
  have hroot : Charge r r (budget (r-1)) := Charge.directions hr' (by omega) (by omega)
  by_cases h4 : r = 4
  · subst r
    exact fits_step hr hs hc hm hl leaf hr' hroot
      (fits_scaled hr hs hc hm hl leaf (by decide) (by decide) (by decide))
      (fits_full hr hs hc hm hl leaf (by decide) (by decide)) (by decide) (by decide)
  have h₁ := count_variable_double (k := r-2) (s := r) (by omega) (by omega)
  have h₂ := count_variable_double (k := r-3) (s := r) (by omega) (by omega)
  rw [show r-2+1 = r-1 by omega] at h₁
  rw [show r-3+1 = r-2 by omega] at h₂
  have two : Fits 𝕂 m S r l (r-2) (3 * count (r-3) r / 2) := by
    simpa only [show r-2-1 = r-3 by omega] using
      fits_scaled hr hs hc hm hl leaf (k := r-2) (by omega) (by omega) (by omega)
  have one : Fits 𝕂 m S r l (r-1) (5 * count (r-2) r / 4) := by
    have ch : Charge (r-1) r (budget (r-1-1)) :=
      Charge.directions (by omega) (by omega) (by omega)
    apply fits_step hr hs hc hm hl leaf (by omega) ch
    · simpa only [show r-1-1 = r-2 by omega] using two
    · exact fits_full hr hs hc hm hl leaf (by omega) (by omega)
    · rw [budget_pos (by omega : 0 < r), show r-1-1 = r-2 by omega]
      omega
    · rw [show r-1-2 = r-3 by omega]
      omega
  apply fits_step hr hs hc hm hl leaf hr' hroot one two
  · rw [budget_pos (by omega : 0 < r)]
  · omega

end SiteSystem

/-- When the maximum cut rank is strictly smaller than the cap, the
previous estimate at the actual rank already fits in half the allowance. -/
theorem half_order_by {F : Type} [RCLike F] {X : Arr F m} (hr : 3 ≤ r)
    (hd : 0 < d) (h : AllCuts r X) (hl : 2 ≤ l) (hsing : ∀ i, (flat {i} X).rank ≤ l)
    (leaf : InterpolateBy F d l) : RankLE (halfOrderK l r d) X := by
  rcases sharp_reduction hd h hsing with hx | ⟨s,n,T,p,A,hs,hsr,hw,hT,hc,hm,hn,rfl⟩
  · exact hx.mono (halfOrderK_pos (by omega) _ _)
  apply RankLE.mapAxes
  have hp := Finset.card_pos.mpr hT
  have ht : T.card ≤ d := by simpa using T.card_le_univ
  rcases hsr.eq_or_lt with rfl | hlt
  · apply (SiteSystem.fits_half hs hT hc hm hn leaf hr p hw).mono
    rw [Finset.card_compl, Fintype.card_fin]
    exact halfOrderK_cost hl _ _ le_rfl hp ht hc
  · apply (SiteSystem.fits_full hs hT hc hm hn leaf (by omega) le_rfl p hw).mono
    rw [Finset.card_compl, Fintype.card_fin]
    exact (orderK_cost hl _ _ le_rfl hp ht hc).trans (orderK_le_half hl hlt hd hs)

theorem half_order_complex {X : Arr ℂ m} (hr : 3 ≤ r) (hd : 0 < d) (h : AllCuts r X)
    (hl : 2 ≤ l) (hsing : ∀ i, (flat {i} X).rank ≤ l) : RankLE (halfOrderK l r d) X :=
  half_order_by hr hd h hl hsing fun q hm C hC =>
    q.ordinaryComplexBy hm C hC.1 hC.2.1

theorem half_order_real {X : Arr ℝ m} (hr : 3 ≤ r) (hd : 0 < d) (h : AllCuts r X)
    (hl : 2 ≤ l) (hsing : ∀ i, (flat {i} X).rank ≤ l) : RankLE (halfOrderK l r d) X :=
  half_order_by hr hd h hl hsing fun q hm C hC =>
    q.ordinaryRealBy hm C hC.1 hC.2.1 hC.2.2

end FlatteningBorderRank
end
end
