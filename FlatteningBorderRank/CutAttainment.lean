module

public import FlatteningBorderRank.LocalLower

/-! # Simultaneously attaining all maximal cut ranks on a prescribed support -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.LocalLower
open SimApprox MvPolynomial

variable {d n k : ℕ} {m : Fin d → ℕ}

/-- The largest rank on one cut is achieved on the prescribed support. -/
theorem maximal_minor (U : Finset (FullIdx m)) (S : Finset (Fin d)) :
    ∃ (Y : Arr ℂ m), (∀ a, a ∉ U → Y a = 0) ∧
      ∀ Z : Arr ℂ m, (∀ a, a ∉ U → Z a = 0) → (flat S Z).rank ≤ (flat S Y).rank := by
  classical
  let V := (Finset.range (Fintype.card (Coord m S) + 1)).filter
    (fun t => ∃ Y : Arr ℂ m, (∀ a, a ∉ U → Y a = 0) ∧ (flat S Y).rank = t)
  have mem (Y : Arr ℂ m) (hY : ∀ a, a ∉ U → Y a = 0) : (flat S Y).rank ∈ V :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (flat S Y).rank_le_card_height), Y,hY,rfl⟩
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image V id ⟨_,mem 0 (fun _ _ => rfl)⟩
  obtain ⟨Y,hY,rfl⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨Y,hY,fun Z hZ => hmax _ (mem Z hZ)⟩

/-- A nonzero polynomial forcing the maximum rank on this cut. -/
theorem minor_condition (U : Finset (FullIdx m)) (S : Finset (Fin d)) :
    ∃ p : MvPolynomial U ℂ, p ≠ 0 ∧ ∀ Y : Arr ℂ m, (∀ a, a ∉ U → Y a = 0) →
      eval (fun a : U => Y a.val) p ≠ 0 →
      ∀ Z : Arr ℂ m, (∀ a, a ∉ U → Z a = 0) → (flat S Z).rank ≤ (flat S Y).rank := by
  classical
  obtain ⟨Z,hZ,hmax⟩ := maximal_minor U S
  obtain ⟨u,v,hdet⟩ := exists_nonsingular_minor (flat S Z) le_rfl
  let T : Arr (MvPolynomial U ℂ) m := fun a => if h : a ∈ U then X ⟨a,h⟩ else 0
  let p := ((flat S T).submatrix u v).det
  have hd (Y : Arr ℂ m) (hY : ∀ a, a ∉ U → Y a = 0) :
      eval (fun a : U => Y a.val) p = ((flat S Y).submatrix u v).det := by
    have he (a) : eval (fun b : U => Y b.val) (T a) = Y a := by
      by_cases ha : a ∈ U <;> simp [T, ha, hY]
    unfold p
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    exact he _
  refine ⟨p, fun h => hdet ?_, fun Y hY hp V hV => (hmax V hV).trans ?_⟩
  · rw [← hd Z hZ, h, map_zero]
  · rw [hd Y hY] at hp
    have hh := (flat S Y).rank_submatrix_le u v
    rwa [Matrix.rank_of_det_ne_zero hp, Fintype.card_fin] at hh

/-- Test border rank against unrestricted approximants, while requiring positive
integer entries throughout U and simultaneous maximal cut ranks on U. -/
theorem supported_maxima (hd : 0 < d) {U : Finset (Fin d → Fin (n+1))}
    (hk : k * (d*n+1) < U.card) :
    ∃ Y : Arr ℕ (format d (n+1)), (∀ a, Y a ≠ 0 ↔ a ∈ U) ∧
      ¬ BorderRankLE (m := format d (n+1)) k (fun a => (Y a : ℂ)) ∧
      ∀ S, ∀ Z : Arr ℂ (format d (n+1)), (∀ a, a ∉ U → Z a = 0) →
        (flat S Z).rank ≤ (flat S (m := format d (n+1)) (fun a => (Y a : ℂ))).rank := by
  classical
  obtain ⟨p,hp,he⟩ := obstruction hd hk
  choose q hq hdet using minor_condition (m := format d (n+1)) U
  have hn : p * (∏ S, q S) * ∏ a : U, X a ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr (fun i _ => hq i)))
      (Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _))
  obtain ⟨x,hx⟩ := nonzero_on_grid hn
  rw [map_mul, map_mul, map_prod, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  let Y : Arr ℕ (format d (n+1)) := fun a => if h : a ∈ U then x ⟨a,h⟩ else 0
  have hy (a : U) : (Y a.val : ℂ) = x a := by simp [Y,a.property]
  refine ⟨Y, ?_, fun h => hx.1.1 ?_, fun S => hdet S (fun a => (Y a : ℂ)) ?_ ?_⟩
  · intro a
    by_cases ha : a ∈ U
    · have ht := hx.2 ⟨a,ha⟩ (Finset.mem_univ _)
      simpa [Y,ha] using ht
    · simp [Y,ha]
  · rw [← funext hy]
    exact he (fun a => (Y a : ℂ)) h
  · intro a ha
    simp [Y,ha]
  · rw [funext hy]
    exact hx.1.2 S (Finset.mem_univ _)

theorem split_weight (S : Finset (Fin d)) (a : Fin d → Fin 2) :
    weight (split_equiv (format d 2) S a).1 + weight (split_equiv (format d 2) S a).2 =
      weight a := by
  let f (i) := if a i = 1 then 1 else 0
  exact (congrArg₂ (· + ·) (S.sum_coe_sort f) (Sᶜ.sum_coe_sort f)).trans
    (S.sum_add_sum_compl f)

/-- Distinct rows and distinct columns matched within the support produce
an identity minor for one choice of entries. -/
theorem cubic_matching {I : Type} [Fintype I] {S : Finset (Fin d)}
    (u : I → S → Fin 2) (v : I → ↥Sᶜ → Fin 2)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (h : ∀ i, weight (u i) + weight (v i) ≤ 3) :
    ∃ Y : Arr ℂ (format d 2), (∀ a, a ∉ ball (Fin d) 3 → Y a = 0) ∧
      Fintype.card I ≤ (flat S Y).rank := by
  classical
  let f := split_equiv (format d 2) S
  let Y : Arr ℂ (format d 2) := fun a => if ∃ i, f a = (u i, v i) then 1 else 0
  have hm : (flat S Y).submatrix u v = 1 := by
    ext i j
    let a := f.symm (u i, v j)
    have ha : f a = (u i,v j) := f.apply_symm_apply _
    have he := flat_apply_split S Y a
    change flat S Y (f a).1 (f a).2 = _ at he
    rw [ha] at he
    have hiff : (∃ t, (u i,v j) = (u t,v t)) ↔ i = j := by
      simp [hu.eq_iff, hv.eq_iff, eq_comm]
    change flat S Y (u i) (v j) = _
    rw [he,Matrix.one_apply]
    simp only [Y,ha,hiff]
  refine ⟨Y, fun a ha => ?_, ?_⟩
  · apply ite_eq_right
    rintro ⟨i,hi⟩
    apply ha
    have he := split_weight S a
    change weight (f a).1 + weight (f a).2 = _ at he
    rw [hi] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ h i⟩
  · rw [← Matrix.rank_one (R := ℂ) (n := I), ← hm]
    exact Matrix.rank_submatrix_le _ _ _

section Layers
variable {A B : Type} [Fintype A] [Fintype B]

theorem complement_words (h : Fintype.card A ≤ Fintype.card B) :
    ∃ f : (A → Fin 2) → B → Fin 2, Function.Injective f ∧
      ∀ a, weight a + weight (f a) = Fintype.card A := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let g (a : A → Fin 2) (i : A) : Fin 2 := if a i = 1 then 0 else 1
  let f a := Function.extend e (g a) (fun _ => 0)
  have he (a i) : f a (e i) = g a i := e.injective.extend_apply _ _ _
  refine ⟨f, ?_, fun a => ?_⟩
  · intro a b hab
    funext i
    have ht := congrFun hab (e i)
    rw [he,he] at ht
    unfold g at ht
    split_ifs at ht <;> omega
  · have hw : weight (g a) = weight (f a) := by
      refine Fintype.sum_of_injective e e.injective _ _ ?_ (fun i => by rw [he])
      intro b hb
      simp only [f, Function.extend_apply' _ _ _ hb]
      decide
    rw [← hw, weight, weight, ← Finset.sum_add_distrib]
    have he' (i) : (if a i = 1 then 1 else 0) + (if g a i = 1 then 1 else 0) = 1 := by
      by_cases h : a i = 1 <;> simp [g,h]
    simp [he']

variable [DecidableEq A]

theorem layer_selection (A : Type) [Fintype A] [DecidableEq A] {l : ℕ} {I : Type}
    [Fintype I] (h : Fintype.card I ≤ (Fintype.card A).choose l) :
    ∃ f : I → A → Fin 2, Function.Injective f ∧ ∀ i, weight (f i) = l := by
  let S := Finset.univ.filter (fun a : A → Fin 2 => weight a = l)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card S by rw [Fintype.card_coe, card_layer]; exact h)
  exact ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective,
    fun i => (Finset.mem_filter.mp (f i).property).2⟩

theorem one_or_zero (A : Type) [Fintype A] [DecidableEq A] :
    Fintype.card (ball A 1) = Fintype.card A + 1 := by
  rw [Fintype.card_coe, card_ball]
  simp [Finset.sum_range_succ, add_comm]

end Layers

/-- Maximum rank on a cut whose smaller side has s sites. -/
def cubicProfile (s t : ℕ) : ℕ :=
  if s ≤ 3 then 2^s else s + 2 + min (s.choose 2) t

theorem choose_two_room {s t : ℕ} (hs : 4 ≤ s) (h : s ≤ t) :
    s+2 ≤ t.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
  have h₁ : 1 ≤ t := by omega
  rw [Nat.mul_sub,Nat.mul_one]
  exact Nat.le_sub_of_add_le (by nlinarith)

theorem profile_lower (S : Finset (Fin d)) (hs : S.card ≤ Sᶜ.card) :
    ∃ Y : Arr ℂ (format d 2), (∀ a, a ∉ ball (Fin d) 3 → Y a = 0) ∧
      cubicProfile S.card Sᶜ.card ≤ (flat S Y).rank := by
  classical
  by_cases h : S.card ≤ 3
  · obtain ⟨v,hv,he⟩ := complement_words
      (show Fintype.card S ≤ Fintype.card ↥Sᶜ by rwa [Fintype.card_coe,Fintype.card_coe])
    have hh := cubic_matching (S := S) (fun a => a) v Function.injective_id hv
      (fun a => (he a).trans_le (by rwa [Fintype.card_coe]))
    simpa only [cubicProfile,h,ite_true,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      using hh
  let l := min (S.card.choose 2) Sᶜ.card
  obtain ⟨p,hp,wp⟩ := layer_selection S (I := Fin l) (l := 2)
    (by rw [Fintype.card_coe,Fintype.card_fin]; exact min_le_left _ _)
  obtain ⟨q,hq,wq⟩ := layer_selection S (I := Unit) (l := 3)
    (by rw [Fintype.card_coe, Fintype.card_unit]; exact Nat.choose_pos (by omega))
  obtain ⟨v,hv,wv⟩ := layer_selection ↥Sᶜ (I := ball S 1) (l := 2)
    (by rw [one_or_zero, Fintype.card_coe, Fintype.card_coe]
        exact (by omega : S.card+1 ≤ S.card+2).trans (choose_two_room (by omega) hs))
  obtain ⟨w,hw,ww⟩ := layer_selection ↥Sᶜ (I := Fin l) (l := 1)
    (by rw [Fintype.card_coe, Fintype.card_fin, Nat.choose_one_right]; exact min_le_right _ _)
  obtain ⟨z,hz,wz⟩ := layer_selection ↥Sᶜ (I := Unit) (l := 0)
    (by rw [Fintype.card_unit,Nat.choose_zero_right])
  have wt (a : ball S 1) : weight a.val ≤ 1 := (Finset.mem_filter.mp a.property).2
  let L := Sum.elim (Subtype.val : ball S 1 → S → Fin 2) (Sum.elim p q)
  let R := Sum.elim v (Sum.elim w z)
  have hL : Function.Injective L := by
    refine Subtype.val_injective.sumElim (hp.sumElim hq ?_) ?_
    · intro a b he
      have := congrArg weight he
      rw [wp,wq] at this
      omega
    · intro a b he
      have ht := (congrArg weight he).symm.trans_le (wt a)
      cases b <;> simp [wp,wq] at ht
  have hR : Function.Injective R := by
    refine hv.sumElim (hw.sumElim hz ?_) ?_
    · intro a b he
      have := congrArg weight he
      rw [ww,wz] at this
      omega
    · intro a b he
      have ht := congrArg weight he
      cases b <;> simp [wv,ww,wz] at ht
  have hmatch : ∀ i, weight (L i) + weight (R i) ≤ 3 := by
    rintro (a|a|a)
    · simpa [L,R,wv] using wt a
    · simp [L,R,wp,ww]
    · simp [L,R,wq,wz]
  obtain ⟨Y,hY,hr⟩ := cubic_matching (S := S) L R hL hR hmatch
  refine ⟨Y,hY,?_⟩
  rw [Fintype.card_sum,one_or_zero,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_unit,Fintype.card_coe] at hr
  simp only [cubicProfile,h,ite_false]
  unfold l at hr
  omega

theorem profile_upper (S : Finset (Fin d)) (Y : Arr ℂ (format d 2))
    (h : ∀ a, a ∉ ball (Fin d) 3 → Y a = 0) :
    (flat S Y).rank ≤ cubicProfile S.card Sᶜ.card := by
  unfold cubicProfile
  split
  · refine (flat S Y).rank_le_card_height.trans ?_
    change Fintype.card (S → Fin 2) ≤ _
    simp
  have h1 := cubic_cuts Y h S
  have h2 : (flat S Y).rank ≤ (ball S 2).card + (ball ↥Sᶜ 0).card := by
    refine rank_cover _ _ _ ?_
    intro u v hu hv
    obtain ⟨a,ha⟩ := (split_equiv (format d 2) S).surjective (u,v)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    refine (flat_apply_split S Y a).trans (h a ?_)
    have he := split_weight S a
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
    simp only [split_equiv, Equiv.coe_fn_mk] at he
    omega
  simp only [card_ball, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_zero_right, Nat.choose_one_right, Fintype.card_coe] at h2
  rw [Finset.card_compl, Fintype.card_fin]
  omega

theorem balanced_profile (d : ℕ) :
    cubicProfile (d/2) (d-d/2) = min (d+2) (2^(d/2)) := by
  by_cases hd : d ≤ 7
  · interval_cases d <;> decide
  have hh : 4 ≤ d/2 := by omega
  have hc := choose_two_room hh le_rfl
  have he (s : ℕ) (hs : 4 ≤ s) : 2*s+3 ≤ 2^s := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s _ ih => rw [pow_succ]; omega
  have := he (d/2) hh
  unfold cubicProfile
  split <;> omega

theorem balanced_values (d : ℕ) :
    (min (d+2) (2^(d/2)) = d+2 ↔ d = 6 ∨ 8 ≤ d) ∧
    (d ≤ 7 → min (d+2) (2^(d/2)) = 2^(d/2)) := by
  by_cases hd : d ≤ 7
  · interval_cases d <;> decide
  have hh : 4 ≤ d/2 := by omega
  have hc := choose_two_room hh le_rfl
  have he := balanced_profile d
  unfold cubicProfile at he
  split at he <;> omega

/-- A single positive integer choice on the ball attains the exact profile
on every cut (oriented with the smaller side first), as well as the
border-rank obstruction. -/
theorem cubic_exact (hd : 0 < d) (hk : 6*k + d < d^2+6) :
    ∃ Y : Arr ℕ (format d 2), (∀ a, Y a ≠ 0 ↔ a ∈ ball (Fin d) 3) ∧
    let Z : Arr ℂ (format d 2) := fun a => (Y a : ℂ)
    ¬ BorderRankLE k Z ∧
    (∀ S : Finset (Fin d), S.card ≤ Sᶜ.card →
      (flat S Z).rank = cubicProfile S.card Sᶜ.card) ∧
    AllCuts (min (d+2) (2^(d/2))) Z ∧
    ∃ S, (flat S Z).rank = min (d+2) (2^(d/2)) := by
  have hc : k * (d*1 + 1) < (ball (Fin d) 3).card := by
    apply Nat.lt_of_mul_lt_mul_left (a := 6)
    rw [card_cubic, mul_one, ← mul_assoc, mul_comm (6*k)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨Y,hY,he,hmax⟩ := supported_maxima (n := 1) hd hc
  let Z : Arr ℂ (format d 2) := fun a => (Y a : ℂ)
  have hZ (a) (ha : a ∉ ball (Fin d) 3) : Z a = 0 := by
    have hy : Y a = 0 := not_ne_iff.mp (fun h => ha ((hY a).mp h))
    simp [Z,hy]
  have ht (S : Finset (Fin d)) (hS : S.card ≤ Sᶜ.card) :
      (flat S Z).rank = cubicProfile S.card Sᶜ.card := by
    obtain ⟨V,hV,hv⟩ := profile_lower S hS
    exact le_antisymm (profile_upper S Z hZ) (hv.trans (hmax S V hV))
  refine ⟨Y,hY,he,ht,fun S => le_min (cubic_cuts Z hZ S) (allCuts (by decide) Z S),?_⟩
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (show d/2 ≤ (Finset.univ : Finset (Fin d)).card by simp; omega)
  refine ⟨S,?_⟩
  rw [ht S (by rw [Finset.card_compl,Fintype.card_fin]; omega),
    Finset.card_compl,Fintype.card_fin,hs,balanced_profile]

end FlatteningBorderRank.LocalLower
end
end
