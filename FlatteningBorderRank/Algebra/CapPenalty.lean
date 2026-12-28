module

public import FlatteningBorderRank.Algebra.CapVariance

/-! # Controlling differences between slots by within-layer variation -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {ι : Type*} {l : Filter ι} {A t : ι → ℝ}
  {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}
  {u : ι → Fin d → Circle} {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ}
  {U : Fin d → Circle} {β y : Fin k → ℝ}
variable {s : ι → ℝ} {σ : ℝ}

theorem capShiftCongr
    (hx : Tendsto x l (𝓝 (fun j _ => y j)))
    (hm : ∀ S T : Finset (Fin d), S.card < k → S.card = T.card →
      GapCongr l s (fun n => mixedMoment (b n) (x n) S)
        (fun n => mixedMoment (b n) (x n) T))
    {i r : Fin d} {Q : Finset (Fin d)} (hi : i ∉ Q) (hr : r ∉ Q)
    (hq : Q.card + 1 < k) (p : Fin d → Fin k) :
    GapCongr l s
      (fun n => ∑ j, b n j * x n j i * ∏ a ∈ Q, (x n j a - x n (p a) a))
      (fun n => ∑ j, b n j * x n j r * ∏ a ∈ Q, (x n j a - x n (p a) a)) := by
  have hh (S : Finset (Fin d)) (hS : S ∈ Q.powerset) :
      GapCongr l s (fun n => mixedMoment (b n) (x n) (insert i S))
        (fun n => mixedMoment (b n) (x n) (insert r S)) := by
    have hs := mem_powerset.mp hS
    apply hm
    · rw [card_insert_of_notMem (mt (@hs i) hi)]
      exact lt_of_le_of_lt (Nat.add_le_add_right (card_le_card hs) 1) hq
    · rw [card_insert_of_notMem (mt (@hs i) hi), card_insert_of_notMem (mt (@hs r) hr)]
  have hp (S) := GapCongr.prod (Q \ S) fun a _ =>
    GapCongr.refl (l := l) (s := s) (((hx.apply_nhds (p a)).apply_nhds a).neg)
  have he (n : ι) (i : Fin d) (hi : i ∉ Q) :
      (∑ S ∈ Q.powerset, mixedMoment (b n) (x n) (insert i S) *
        ∏ a ∈ Q \ S, -x n (p a) a) =
      ∑ j, b n j * x n j i * ∏ a ∈ Q, (x n j a - x n (p a) a) := by
    simp only [sub_eq_add_neg, prod_add, mixedMoment, sum_mul, mul_assoc, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun S hS => ?_
    rw [prod_insert (show i ∉ S from fun h => hi (mem_powerset.mp hS h))]
    ring
  exact (GapCongr.sum Q.powerset fun S hS => (hh S hS).mul (hp S)).congr
    (Eventually.of_forall fun n => he n i hi) (Eventually.of_forall fun n => he n r hr)

/-- Kill all but a pair of terms in the difference of two shifted
moments. The multipliers of their two slot differences have the same
nonzero limit after multiplication by the limiting node differences. -/
theorem capPairCongr
    (hkd : k ≤ d) (hx : Tendsto x l (𝓝 (fun j _ => y j)))
    (hb : Tendsto b l (𝓝 β))
    (hl : Matches β (fun j (_ : Fin d) => y j) σ)
    (hm : ∀ S T : Finset (Fin d), S.card < k → S.card = T.card →
      GapCongr l s (fun n => mixedMoment (b n) (x n) S)
        (fun n => mixedMoment (b n) (x n) T))
    (i r : Fin d) (j a : Fin k) :
    ∃ C D : ι → ℝ, Tendsto C l (𝓝 σ) ∧ Tendsto D l (𝓝 σ) ∧
      GapCongr l s (fun n => (x n j i - x n j r) * C n)
        (fun n => (x n a i - x n a r) * D n) := by
  by_cases hir : i = r
  · subst r
    refine ⟨fun _ => σ, fun _ => σ, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
    simpa only [sub_self, zero_mul] using (GapCongr.const (l := l) (s := s) 0)
  by_cases hja : j = a
  · subst a
    exact ⟨fun _ => σ, fun _ => σ, tendsto_const_nhds, tendsto_const_nhds,
      GapCongr.refl ((((hx.apply_nhds j).apply_nhds i).sub
        ((hx.apply_nhds j).apply_nhds r)).mul_const σ)⟩
  obtain ⟨f,hf,ha,hj⟩ := pair_assignment hkd hja hir
  let : Nonempty (Fin k) := ⟨j⟩
  let E := (univ.erase j).erase a
  let Q := E.image f
  let p := Function.invFun f
  have hi : i ∉ Q := by
    rintro h
    obtain ⟨z,hz,hzi⟩ := mem_image.mp h
    exact (mem_erase.mp hz).1 (hf (hzi.trans ha.symm))
  have hr : r ∉ Q := by
    rintro h
    obtain ⟨z,hz,hzr⟩ := mem_image.mp h
    exact (mem_erase.mp (mem_erase.mp hz).2).1 (hf (hzr.trans hj.symm))
  have ham : a ∈ univ.erase j := mem_erase.mpr ⟨Ne.symm hja, mem_univ _⟩
  have hjm : j ∈ univ.erase a := mem_erase.mpr ⟨hja, mem_univ _⟩
  have hq : Q.card + 1 < k := by
    rw [show Q = _ from rfl, card_image_of_injective _ hf, show E = _ from rfl,
      card_erase_of_mem ham, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hk : 1 < k := by
      by_contra! h
      exact hja (Fin.ext (by omega))
    omega
  let W (n : ι) (q : Fin k) := b n q * ∏ z ∈ E, (x n q (f z) - x n z (f z))
  have ht (q : Fin k) : Tendsto (fun n => W n q) l
      (𝓝 (β q * ∏ z ∈ E, (y q - y z))) :=
    (hb.apply_nhds q).mul (tendsto_finsetProd E fun z _ =>
      ((hx.apply_nhds q).apply_nhds _).sub ((hx.apply_nhds z).apply_nhds _))
  let C (n : ι) := W n j * (y j - y a)
  let D (n : ι) := W n a * (y a - y j)
  refine ⟨C,D,?_,?_,?_⟩
  · have ht' := (ht j).mul_const (y j - y a)
    rw [mul_right_comm, mul_assoc, mul_prod_erase _ (fun z => y j - y z) ham, hl.isolate j hf] at ht'
    exact ht'
  · have ht' := (ht a).mul_const (y a - y j)
    rw [show E = (univ.erase a).erase j from erase_right_comm,
      mul_right_comm, mul_assoc, mul_prod_erase _ (fun z => y a - y z) hjm, hl.isolate a hf] at ht'
    exact ht'
  have he (n : ι) (u : Fin d) :
      (∑ q, b n q * x n q u * ∏ z ∈ Q, (x n q z - x n (p z) z)) =
      x n j u * W n j + x n a u * W n a := by
    have hp (z) : p (f z) = z := Function.leftInverse_invFun hf z
    simp only [Q, prod_image hf.injOn, hp]
    rw [← add_sum_erase _ _ (mem_univ j), sum_eq_single_of_mem a ham]
    · unfold W
      ring
    · intro q hq hqa
      rw [prod_eq_zero (show q ∈ E from mem_erase.mpr ⟨hqa,hq⟩) (sub_self _), mul_zero]
  have h := capShiftCongr hx hm hi hr hq p
  have hj' := ((hx.apply_nhds j).apply_nhds r).mul (ht j)
  have ha' := ((hx.apply_nhds a).apply_nhds i).mul (ht a)
  refine ((h.sub (GapCongr.refl (hj'.add ha'))).mul (GapCongr.const (y j-y a))).congr
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · dsimp only
    rw [he]
    unfold C
    ring
  · dsimp only
    rw [he]
    unfold D
    ring

/-- The centering identity kills the common translation. The divided
differences of the centering function tend to one. -/
theorem capSlotCongr (h : GapConvergence l c A t w v u b x U β (fun j _ => y j))
    (hkd : k ≤ d) (hl : Matches β (fun j (_ : Fin d) => y j) σ) (hs : σ ≠ 0)
    (hm : ∀ S T : Finset (Fin d), S.card < k → S.card = T.card →
      GapCongr l s (fun n => mixedMoment (b n) (x n) S)
        (fun n => mixedMoment (b n) (x n) T))
    (i r : Fin d) (j : Fin k) :
    GapCongr l s (fun n => x n j i) (fun n => x n j r) := by
  choose C D hC hD hrel using fun a => capPairCongr hkd h.nodes h.weights hl hm i r j a
  let L (a : Fin k) (n : ι) := (1 - (t n * x n a i) * (t n * x n a r)) /
      ((1 + (t n * x n a i)^2) * (1 + (t n * x n a r)^2))
  have hL (a) : Tendsto (L a) l (𝓝 1) := by
    have hi := h.scale.mul ((h.nodes.apply_nhds a).apply_nhds i)
    have hr := h.scale.mul ((h.nodes.apply_nhds a).apply_nhds r)
    simpa using! (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hi.mul hr)).div
      (((hi.pow 2).const_add 1).mul ((hr.pow 2).const_add 1)) (by simp)
  let P (n : ι) := ∑ a, C a n * (L a n / D a n)
  have hp : Tendsto P l (𝓝 (k : ℝ)) := by
    simpa [P, ← mul_div_assoc, hs] using
      tendsto_finsetSum univ fun a _ => (hC a).mul ((hL a).div (hD a) hs)
  have hrel' (a : Fin k) : GapCongr l s
      (fun n => (x n j i - x n j r) * (C a n * (L a n / D a n)))
      (fun n => x n a i / (1 + (t n * x n a i)^2) -
        x n a r / (1 + (t n * x n a r)^2)) := by
    refine ((hrel a).mul (GapCongr.refl ((hL a).div (hD a) hs))).congr
      (Eventually.of_forall fun n => mul_assoc _ _ _) ?_
    filter_upwards [(hD a).eventually_ne hs] with n hn
    simp only [L, Pi.div_apply]
    have hi : 0 < 1 + (t n * x n a i)^2 := by positivity
    have hr : 0 < 1 + (t n * x n a r)^2 := by positivity
    field_simp
    ring
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt j.isLt).ne'
  refine GapCongr.cancel (p := P) ?_ hp hk
  have hsum := GapCongr.sum univ fun a _ => hrel' a
  have hpr := ((h.nodes.apply_nhds j).apply_nhds r).mul hp
  refine (hsum.add (GapCongr.refl hpr)).congr (Eventually.of_forall fun n => ?_) ?_
  · dsimp only [P]
    rw [← mul_sum, sub_mul, sub_add_cancel]
  · filter_upwards [h.charts] with n hn
    simp only [sum_sub_distrib, hn.2.1, sub_zero, zero_add]

/-- Slot averages have the same penalty estimate as pairwise differences. -/
def capMean (x : Fin k → Fin d → ℝ) (j : Fin k) : ℝ := (∑ i, x j i) / d

theorem capMean_tendsto (hd : 0 < d) (hx : Tendsto x l (𝓝 (fun j _ => y j))) :
    Tendsto (fun n => capMean (x n)) l (𝓝 y) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  simpa only [capMean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℝ) ≠ 0)] using
      (tendsto_finsetSum univ fun i _ => (hx.apply_nhds j).apply_nhds i).div_const (d : ℝ)

theorem capMean_zero (hd : 0 < d) (x : Fin k → Fin d → ℝ) (j : Fin k) :
    (∑ i, (x j i - capMean x j)) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, capMean,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℝ) ≠ 0), sub_self]

theorem capMean_congr (hd : 0 < d)
    (h : ∀ i r j, GapCongr l s (fun n => x n j i) (fun n => x n j r)) (j : Fin k) (i : Fin d) :
    GapCongr l s (fun n => x n j i) (fun n => capMean (x n) j) := by
  have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine GapCongr.cancel (p := fun _ => (d : ℝ)) ?_ tendsto_const_nhds hn
  refine (GapCongr.sum univ fun r _ => h i r j).congr
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · simp only [capMean, div_mul_cancel₀ _ hn]

end FlatteningBorderRank.RealExample
end
end
