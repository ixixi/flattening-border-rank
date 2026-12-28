module

public import FlatteningBorderRank.Support
public import FlatteningBorderRank.Assembly
public import SimApprox.Distance

/-! # The W tensor: linear ordinary rank and constant border rank -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open SimApprox Filter Topology

variable {d r : ℕ} {m : Fin d → ℕ} {𝕂 : Type}

theorem RankLE.allCuts [Field 𝕂] {X : Arr 𝕂 m} (h : RankLE r X) : AllCuts r X := by
  obtain ⟨s, hs, v, hv⟩ := h
  intro S
  let A := Matrix.of fun (u : Coord m S) (t : Fin s) => ∏ i : S, v t i.val (u i)
  let B := Matrix.of fun (t : Fin s) (w : Coord m Sᶜ) => ∏ i : ↥Sᶜ, v t i.val (w i)
  have he : flat S X = A * B := by
    ext u w
    obtain ⟨a, ha⟩ := (split_equiv m S).surjective (u, w)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
    refine (flat_apply_split S X a).trans ?_
    rw [hv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    let f := fun i => v t i (a i)
    exact ((congrArg₂ (· * ·) (S.prod_coe_sort f) (Sᶜ.prod_coe_sort f)).trans
      (S.prod_mul_prod_compl f)).symm
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans
    (A.rank_le_card_width.trans ((Fintype.card_fin _).trans_le hs))

theorem BorderRankLE.allCuts [RCLike 𝕂] {X : Arr 𝕂 m} (h : BorderRankLE r X) :
    AllCuts r X := by
  obtain ⟨Y, hY, he⟩ := jointError_attained r X
  have hz : jointError r X ^ 2 = 0 := by
    by_contra hn
    obtain ⟨Z, hZ, herr⟩ := h _ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn))
    exact herr.not_ge (jointError_sq_le X hZ.allCuts)
  rw [hz, ← dist_array_sq] at he
  have eq := dist_eq_zero.mp (sq_eq_zero_iff.mp he)
  exact (show Y = X from congrArg WithLp.ofLp eq.symm) ▸ hY

namespace WExample
abbrev format (d : ℕ) : Fin d → ℕ := fun _ => 2

def weight (a : Fin d → Fin 2) : ℕ := ∑ i, if a i = 1 then 1 else 0

/-- W with an extra coefficient at the all-zero index, for the substitution argument. -/
def shifted [Field 𝕂] (d : ℕ) (c : 𝕂) : Arr 𝕂 (format d) :=
  fun a => if weight a = 0 then c else if weight a = 1 then 1 else 0

def W (d : ℕ) : Arr ℂ (format d) := shifted d 0

theorem shifted_cons [Field 𝕂] (c : 𝕂) (a : Fin d → Fin 2) :
    shifted (d+1) c (Fin.cons (α := fun _ => Fin 2) 0 a) = shifted d c a ∧
    shifted (d+1) c (Fin.cons (α := fun _ => Fin 2) 1 a) =
      if weight a = 0 then 1 else 0 := by
  simp only [shifted, weight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp

theorem lower [Field 𝕂] (c : 𝕂) (hd : 0 < d) (h : RankLE r (shifted d c)) : d ≤ r := by
  induction d generalizing c r with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    obtain ⟨s, hs, v, hv⟩ := h
    have hex : ∃ t, v t 0 1 ≠ 0 := by
      by_contra! he
      have hz := hv (Fin.cons (α := fun _ => Fin 2) 1 (fun _ => 0))
      rw [(shifted_cons c _).2] at hz
      simp [weight, Fin.prod_univ_succ, he] at hz
    obtain ⟨k, hk⟩ := hex
    have hk' := k.isLt
    by_cases hd' : d = 0
    · omega
    let z := -(v k 0 0 / v k 0 1)
    let w := fun i : Fin 2 => if i = 0 then (1 : 𝕂) else z
    have hann : ∑ i, w i * v k 0 i = 0 := by
      simp [w, Fin.sum_univ_two, z, neg_mul, div_mul_cancel₀ _ hk]
    have h' := rank_contract_head (by omega : 0 < d) (X := shifted (d+1) c) v hv k w hann
    have he : (fun a : Fin d → Fin 2 =>
        ∑ i, w i * shifted (d+1) c (Fin.cons (α := fun _ => Fin 2) i a)) =
        shifted d (c + z) := by
      funext a
      rw [Fin.sum_univ_two, (shifted_cons c _).1, (shifted_cons c _).2]
      by_cases h0 : weight a = 0 <;> simp [w, shifted, h0]
    rw [he] at h'
    have := ih (c + z) (by omega) h'
    omega

theorem upper (d : ℕ) : RankLE d (W d) := by
  let v (i j : Fin d) (b : Fin 2) : ℂ := if (j = i ↔ b = 1) then 1 else 0
  refine ⟨d, le_rfl, v, fun a => ?_⟩
  let S := Finset.univ.filter (fun i => a i = 1)
  have hweight : weight a = S.card := by simp [weight, S, Finset.sum_boole]
  have he (i) : (∏ j, v i j (a j)) = if S = {i} then 1 else 0 := by
    have hh : (∀ j, j = i ↔ a j = 1) ↔ S = {i} := by
      simp only [Finset.ext_iff, S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact forall_congr' fun _ => iff_comm
    simp only [v, Fintype.prod_ite_zero, Finset.prod_const_one, hh]
  simp_rw [he]
  unfold W shifted
  rw [hweight]
  by_cases h : S.card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    simp [hi]
  · have hn : ∀ i, S ≠ {i} := fun i hi => h (Finset.card_eq_one.mpr ⟨i, hi⟩)
    simp [h, hn]

theorem ordinary (d : ℕ) (r : ℕ) : RankLE r (W d) ↔ d ≤ r := by
  refine ⟨fun h => ?_, fun hr => (upper d).mono hr⟩
  by_cases hd : d = 0
  · omega
  exact lower (0 : ℂ) (by omega) h

def path (d : ℕ) (t : ℂ) : Arr ℂ (format d) :=
  fun a => if weight a = 0 then 0 else t ^ (weight a - 1)

theorem path_rank (hd : 0 < d) {t : ℂ} (ht : t ≠ 0) : RankLE 2 (path d t) := by
  rw [← Fintype.card_fin 2]
  apply rank_of_weighted hd (fun i : Fin 2 => if i = 0 then t⁻¹ else -t⁻¹)
    (fun i _ b => (if i = 0 then t else 0) ^ (if b = 1 then (1 : ℕ) else 0))
  intro a
  rw [Fin.sum_univ_two, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  simp only [path, weight, ite_true, one_ne_zero, ite_false]
  suffices aux : ∀ k : ℕ, (if k = 0 then 0 else t ^ (k-1)) =
      t⁻¹ * t ^ k + -t⁻¹ * 0 ^ k from aux (weight a)
  intro k
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, zero_pow (Nat.succ_ne_zero _),
      mul_zero, add_zero, pow_succ']
    rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]

theorem path_zero (d : ℕ) : path d 0 = W d := by
  funext a
  unfold path W shifted
  by_cases h : weight a = 0
  · simp [h]
  by_cases h' : weight a = 1
  · simp [h']
  simp [h, h', zero_pow (show weight a - 1 ≠ 0 by omega)]

theorem border (hd : 0 < d) : BorderRankLE 2 (W d) := by
  intro η hη
  let f (t : ℂ) := sqF (W d - path d t)
  have hc : Continuous f := by
    unfold f sqF
    apply continuous_finsetSum
    intro a _
    simp only [Pi.sub_apply, path]
    split <;> fun_prop
  have h0 : f 0 = 0 := by simp [f, path_zero, sqF]
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 0) :=
    h0 ▸ hc.continuousWithinAt (x := 0) (s := {0}ᶜ)
  obtain ⟨t, he, hn⟩ := ((ht.eventually_lt_const hη).and eventually_mem_nhdsWithin).exists
  exact ⟨path d t, path_rank hd hn, he⟩

theorem allCuts (hd : 0 < d) : AllCuts 2 (W d) := (border hd).allCuts

theorem not_border_one (hd : 2 ≤ d) : ¬ BorderRankLE 1 (W d) := by
  intro h
  have := (ordinary d 1).mp (rank_one_of_allCuts (by omega) h.allCuts)
  omega

end WExample
end FlatteningBorderRank
end
end
