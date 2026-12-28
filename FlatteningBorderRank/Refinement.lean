module

public import FlatteningBorderRank.SiteSplit
public import FlatteningBorderRank.Binary

/-! # Bounds from all flattenings with a separate cap on singleton ranks -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank

open SimApprox Module

/-- The local dimension is measured after compression to singleton supports. -/
def localK (l r : ℕ) : ℕ :=
  l ^ (2 * (r-1) - 1) * Nat.choose (2 * (r-1)) (r-1)

/-- No local dimension restriction is needed for this choice. -/
def sharpK (r : ℕ) : ℕ := localK r r

variable {d r l : ℕ} {m : Fin d → ℕ}

@[simp] theorem localK_one (l : ℕ) : localK l 1 = 1 := by simp [localK]
@[simp] theorem sharpK_one : sharpK 1 = 1 := localK_one _

theorem localK_mono (hl : 1 ≤ l) : Monotone (localK l) := by
  intro a b hab
  unfold localK
  refine Nat.mul_le_mul (Nat.pow_le_pow_right hl (by omega)) ?_
  refine (Nat.choose_le_choose _ (show 2 * (a-1) ≤ 2 * (b-1) by omega)).trans ?_
  simpa using Nat.choose_le_middle (a-1) (2 * (b-1))

theorem localK_mono_left (r : ℕ) : Monotone (fun l => localK l r) :=
  fun _ _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)

theorem localK_pos (hl : 1 ≤ l) (hr : 1 ≤ r) : 1 ≤ localK l r :=
  (localK_one l).symm.trans_le (localK_mono hl hr)

theorem localK_exponential (hl : 1 ≤ l) (r : ℕ) :
    localK l r ≤ (4 * l ^ 2) ^ (r-1) := by
  unfold localK
  rw [mul_pow, ← pow_mul, Nat.mul_comm, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right hl (Nat.sub_le _ _))

theorem localK_binary (r : ℕ) : localK 2 r = binaryK r := rfl

theorem localK_le_sharpK (hl : l ≤ r) : localK l r ≤ sharpK r := localK_mono_left r hl

theorem binaryK_le_sharpK (hr : 1 ≤ r) : binaryK r ≤ sharpK r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  exact localK_le_sharpK hr

theorem singleton_le_dim {𝕂 : Type} [Field 𝕂] (X : Arr 𝕂 m) (i : Fin d) :
    (flat {i} X).rank ≤ m i := by
  apply (flat {i} X).rank_le_card_height.trans
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort ({i} : Finset (Fin d)) m, Finset.prod_singleton]

theorem singleton_complexify {X : Arr ℝ m} (h : ∀ i, (flat {i} X).rank ≤ l) (i : Fin d) :
    (flat {i} (m := m) (fun a => (X a : ℂ))).rank ≤ l := by
  apply (rank_le_iff_minors _ l).mpr
  intro u v
  have he := congrArg Complex.ofRealHom ((rank_le_iff_minors _ l).mp (h i) u v)
  rw [RingHom.map_det, map_zero] at he
  exact he

/-- Compress to the smaller of the singleton cap and the actual maximum
rank. The local recovery maps force that maximum to persist. -/
theorem sharp_reduction {𝕂 : Type} [RCLike 𝕂] {X : Arr 𝕂 m}
    (hd : 0 < d) (h : AllCuts r X) (hl : ∀ i, (flat {i} X).rank ≤ l) :
    RankLE 1 X ∨ ∃ (s : ℕ) (n : Fin d → ℕ) (S : Finset (Fin d))
      (q : SiteSystem 𝕂 n S s) (A : (i : Fin d) → Matrix (Fin (m i)) (Fin (n i)) 𝕂),
      2 ≤ s ∧ s ≤ r ∧ finrank 𝕂 q.W ≤ s ∧ S.Nonempty ∧ S.card ≤ 2 * (s-1) ∧
      (∀ i, n i ≤ s) ∧ (∀ i, n i ≤ l) ∧ mapAxes A q.value = X := by
  obtain ⟨P, _, hP⟩ := Finset.exists_max_image Finset.univ
    (fun S => (flat S X).rank) Finset.univ_nonempty
  let s := (flat P X).rank
  have hs : AllCuts s X := fun S => hP S (Finset.mem_univ _)
  by_cases hsmall : s ≤ 1
  · exact .inl (rank_one_of_allCuts hd (fun S => (hs S).trans hsmall))
  obtain ⟨n,Y,A,hn,hY,hA⟩ := compress_supports hs (fun i => le_min (hs {i}) (hl i))
  have ht := rank_flat_mapAxes A P Y
  rw [hA] at ht
  obtain ⟨p⟩ := exists_pivot (by omega : 0 < s) ht
  obtain ⟨q,hq,hw,hS,hcard⟩ := p.siteSystem (by omega) hY
  exact .inr ⟨s,n,_,q,A,by omega,h P,hw,hS,hcard,fun i => (le_min_iff.mp (hn i)).1,
    fun i => (le_min_iff.mp (hn i)).2, by rw [hq,hA]⟩

theorem localK_cost {s p : ℕ} (hl : 1 ≤ l) (hs : s ≤ r) (hp : p ≤ 2 * (s-1)) :
    l ^ (p-1) * count s s ≤ localK l r := by
  apply le_trans _ (localK_mono hl hs)
  unfold localK count
  rw [two_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl (by omega))

theorem local_ordinary_bound {N : ℕ} {𝕂 : Type} [RCLike 𝕂] {X : Arr 𝕂 m}
    (hd : 0 < d) (h : AllCuts r X) (hN : 1 ≤ N)
    (cost : ∀ s p, s ≤ r → 1 ≤ p → p ≤ d → p ≤ 2 * (s-1) →
      l ^ (p-1) * (d-p+1) * count s s ≤ N)
    (hsing : ∀ i, (flat {i} X).rank ≤ l)
    (leaf : ∀ {s k} {n : Fin d → ℕ} {Y : Arr 𝕂 n} (q : Presentation s Y k),
      (∀ i, n i ≤ l) → RankLE (l ^ (q.K.card-1) * (q.Kᶜ.card+1) * count k s) Y) :
    RankLE N X := by
  rcases sharp_reduction hd h hsing with hx | ⟨s,n,S,q,A,hs,hsr,hw,hS,hc,hm,hn,rfl⟩
  · exact hx.mono hN
  apply RankLE.mapAxes
  apply (q.ordinary hs hw hS hc hm hn (fun p => leaf p hn)).mono
  rw [Finset.card_compl, Fintype.card_fin]
  exact cost s S.card hsr (Finset.card_pos.mpr hS)
    (by simpa using S.card_le_univ) hc

theorem local_ordinary {𝕂 : Type} [RCLike 𝕂] {X : Arr 𝕂 m}
    (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X)
    (hl : 1 ≤ l) (hsing : ∀ i, (flat {i} X).rank ≤ l)
    (leaf : ∀ {s k} {n : Fin d → ℕ} {Y : Arr 𝕂 n} (q : Presentation s Y k),
      (∀ i, n i ≤ l) → RankLE (l ^ (q.K.card-1) * (q.Kᶜ.card+1) * count k s) Y) :
    RankLE (d * localK l r) X := by
  refine local_ordinary_bound hd h (Nat.mul_pos hd (localK_pos hl hr)) ?_ hsing leaf
  intro s p hsr hp hpd hc
  rw [Nat.mul_comm _ (d-p+1), Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (localK_cost hl hsr hc)

/-- Complex border and ordinary rank under both caps. -/
theorem local_complex {X : Arr ℂ m} (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X)
    (hl : 1 ≤ l) (hsing : ∀ i, (flat {i} X).rank ≤ l) :
    BorderRankLE (localK l r) X ∧ RankLE (d * localK l r) X := by
  refine ⟨?_, local_ordinary hr hd h hl hsing (fun q => q.ordinaryComplexAt)⟩
  rcases sharp_reduction hd h hsing with hx | ⟨s,n,S,q,A,hs,hsr,hw,hS,hc,hm,hn,rfl⟩
  · exact (hx.mono (localK_pos hl hr)).border
  exact ((q.border hs hw hS hc hm hn).mono (localK_cost hl hsr hc)).mapAxes A

/-- Only the border assertion uses complexification. -/
theorem local_real {X : Arr ℝ m} (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X)
    (hl : 1 ≤ l) (hsing : ∀ i, (flat {i} X).rank ≤ l) :
    BorderRankLE (m := m) (localK l r) (fun a => (X a : ℂ)) ∧ RankLE (d * localK l r) X :=
  ⟨(local_complex hr hd (allCuts_complexify h) hl (singleton_complexify hsing)).1,
    local_ordinary hr hd h hl hsing (fun q => q.ordinaryRealAt)⟩

theorem sharp_complex {X : Arr ℂ m} (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X) :
    BorderRankLE (sharpK r) X ∧ RankLE (d * sharpK r) X :=
  local_complex hr hd h hr (fun i => h {i})

theorem sharp_real {X : Arr ℝ m} (hr : 1 ≤ r) (hd : 0 < d) (h : AllCuts r X) :
    BorderRankLE (m := m) (sharpK r) (fun a => (X a : ℂ)) ∧ RankLE (d * sharpK r) X :=
  local_real hr hd h hr (fun i => h {i})

/-- Retain the actual degree of the product instead of bounding the line
sample count by d. The largest allowable readout size gives a uniform cap. -/
def orderK (l r d : ℕ) : ℕ :=
  let t := min d (2 * (r-1))
  l ^ (t-1) * (d-t+1) * count r r

theorem orderK_mono_sites (hl : 2 ≤ l) {p t : ℕ}
    (hp : 1 ≤ p) (ht : p ≤ t) (hd : t ≤ d) :
    l ^ (p-1) * (d-p+1) ≤ l ^ (t-1) * (d-t+1) := by
  induction t, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    apply (ih (by omega)).trans
    rw [Nat.succ_sub_one, show l ^ t = l ^ (t-1) * l by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)], Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.mul_le_mul_right _ hl))

theorem orderK_cost (hl : 2 ≤ l) (s p : ℕ) (hs : s ≤ r) (hp : 1 ≤ p)
    (hpd : p ≤ d) (hc : p ≤ 2 * (s-1)) :
    l ^ (p-1) * (d-p+1) * count s s ≤ orderK l r d := by
  apply Nat.mul_le_mul (orderK_mono_sites hl hp (le_min hpd (by omega)) (min_le_left _ _))
  exact (count_mono_right s hs).trans (by
    rw [count_symm s]
    exact count_mono_right r hs)

theorem orderK_pos (hl : 1 ≤ l) (r d : ℕ) : 1 ≤ orderK l r d := by
  unfold orderK
  exact Nat.mul_pos (Nat.mul_pos (pow_pos hl _) (Nat.succ_pos _)) (Nat.choose_pos (by omega))

theorem orderK_le (hr : 2 ≤ r) (hl : 2 ≤ l) (hd : 1 ≤ d) :
    orderK l r d ≤ d * localK l r := by
  let t := min d (2 * (r-1))
  change l ^ (t-1) * (d-t+1) * count r r ≤ _
  rw [Nat.mul_comm _ (d-t+1), Nat.mul_assoc]
  exact Nat.mul_le_mul (by unfold t; omega)
    (localK_cost (by omega) le_rfl (min_le_right _ _))

theorem orderK_lt (hr : 2 ≤ r) (hl : 2 ≤ l) (hd : 2 ≤ d) :
    orderK l r d < d * localK l r := by
  let t := min d (2 * (r-1))
  change l ^ (t-1) * (d-t+1) * count r r < _
  rw [Nat.mul_comm _ (d-t+1), Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (localK_cost (by omega : 1 ≤ l)
    (le_rfl : r ≤ r) (min_le_right d _))).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by unfold t; omega) (localK_pos (by omega) (by omega)))

theorem orderK_large (l : ℕ) (hd : 2 * (r-1) ≤ d) :
    orderK l r d = (d - 2 * (r-1) + 1) * localK l r := by
  simp only [orderK, min_eq_right hd]
  simp only [localK, count, two_mul]
  rw [Nat.mul_comm _ (d - _ + 1), Nat.mul_assoc]

theorem order_complex {X : Arr ℂ m} (hd : 0 < d) (h : AllCuts r X)
    (hl : 2 ≤ l) (hsing : ∀ i, (flat {i} X).rank ≤ l) : RankLE (orderK l r d) X :=
  local_ordinary_bound hd h (orderK_pos (by omega) _ _) (orderK_cost hl) hsing
    (fun q => q.ordinaryComplexAt)

theorem order_real {X : Arr ℝ m} (hd : 0 < d) (h : AllCuts r X)
    (hl : 2 ≤ l) (hsing : ∀ i, (flat {i} X).rank ≤ l) : RankLE (orderK l r d) X :=
  local_ordinary_bound hd h (orderK_pos (by omega) _ _) (orderK_cost hl) hsing
    (fun q => q.ordinaryRealAt)

/-- The elementary expansion on all but one compressed axis is useful
when the order is small compared with the cut cap. -/
theorem support_rank {𝕂 : Type} [RCLike 𝕂] {X : Arr 𝕂 m}
    (hd : 0 < d) (h : AllCuts r X) (hsing : ∀ i, (flat {i} X).rank ≤ l) :
    RankLE (l ^ (d-1)) X := by
  obtain ⟨n,Y,A,hn,_,rfl⟩ := compress_supports h hsing
  apply RankLE.mapAxes
  refine (rank_of_separated Finset.univ ⟨⟨0,hd⟩, Finset.mem_univ _⟩ hn (I := Unit)
    (fun x _ => Y fun i => x ⟨i,Finset.mem_univ _⟩) (fun _ _ _ => 1) ?_).mono (by simp)
  intro a
  simp

end FlatteningBorderRank
end
end
