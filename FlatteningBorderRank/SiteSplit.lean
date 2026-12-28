module

public import FlatteningBorderRank.Upstream
public import FlatteningBorderRank.Interpolation.Bounds

/-! # Eliminating noncommuting directions one at a time -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank

open SimApprox Module

/-- Subadditivity with independent choices of approximants. -/
theorem BorderRankLE.add {d r s : ℕ} {m : Fin d → ℕ} {𝕂 : Type} [NormedField 𝕂]
    {X Y : Arr 𝕂 m} (hx : BorderRankLE r X) (hy : BorderRankLE s Y) :
    BorderRankLE (r+s) (X+Y) := by
  intro η hη
  obtain ⟨U,hu,heu⟩ := hx (η/4) (by positivity)
  obtain ⟨V,hv,hev⟩ := hy (η/4) (by positivity)
  refine ⟨U+V, hu.add hv, ?_⟩
  calc
    _ ≤ 2 * sqF (X-U) + 2 * sqF (Y-V) := by
      rw [show X+Y-(U+V) = (X-U)+(Y-V) by abel]
      simp only [sqF, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
      refine Finset.sum_le_sum fun a _ => ?_
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      nlinarith [sq_nonneg (‖(X-U) a‖ - ‖(Y-V) a‖)]
    _ < _ := by linarith

/-- The sites outside S commute across sites. The containing space W need
not be an algebra, and choices at a single site need not commute. -/
structure SiteSystem (𝕂 : Type) [Field 𝕂] {d : ℕ} (m : Fin d → ℕ)
    (S : Finset (Fin d)) (r : ℕ) where
  M : ∀ i, Fin (m i) → Square r 𝕂
  cross : ∀ i ∈ Sᶜ, ∀ j ∈ Sᶜ, i ≠ j → ∀ b c, Commute (M i b) (M j c)
  L : Coord m S → Square r 𝕂 →ₗ[𝕂] 𝕂
  W : Submodule 𝕂 (Square r 𝕂)
  one : 1 ∈ W
  mem : ∀ i ∈ Sᶜ, ∀ b, M i b ∈ W

namespace SiteSystem

variable {𝕂 : Type} [Field 𝕂] {d r k l : ℕ} {m : Fin d → ℕ} {S : Finset (Fin d)}
  (p : SiteSystem 𝕂 m S r)
local notation "Mat" => Square r 𝕂

def value : Arr 𝕂 m := fun a => p.L (fun i => a i.val)
  (Sᶜ.noncommProd (fun i => p.M i (a i))
    (fun i hi j hj h => p.cross i hi j hj h _ _))

/-- Normalize a nonzero entry of the commutator with B. -/
theorem separating_form {A B : Mat} (h : ¬ Commute A B) :
    ∃ f : Mat →ₗ[𝕂] 𝕂, f A = 1 ∧ ∀ T, Commute T B → f T = 0 := by
  let g := LinearMap.mulRight 𝕂 B - LinearMap.mulLeft 𝕂 B
  have hn : ¬ ∀ i j, g A i j = (0 : Mat) i j := fun he =>
    h (sub_eq_zero.mp (Matrix.ext_iff.mp he))
  push Not at hn
  obtain ⟨i,j,hij⟩ := hn
  let c := Matrix.entryLinearMap 𝕂 𝕂 i j ∘ₗ g
  have hne : c A ≠ 0 := hij
  refine ⟨(c A)⁻¹ • c, inv_mul_cancel₀ hne, fun T ht => ?_⟩
  have hz : g T = 0 := sub_eq_zero.mpr ht.eq
  simp [c, hz]

/-- Substitute new choices on a single site and multiply the readout by A. -/
def changeSite (i : Fin d) (_hi : i ∈ Sᶜ) (T : Fin (m i) → Mat) (A : Mat)
    (W : Submodule 𝕂 Mat) (hW : 1 ∈ W) (ht : ∀ b, T b ∈ W)
    (ho : ∀ j ∈ Sᶜ, j ≠ i → ∀ b, p.M j b ∈ W)
    (hc : ∀ j ∈ Sᶜ, i ≠ j → ∀ b c, Commute (T b) (p.M j c)) :
    SiteSystem 𝕂 m S r where
  M := Function.update p.M i T
  cross j hj k hk h b c := by
    by_cases h₁ : j = i
    · subst j
      rw [Function.update_self, Function.update_of_ne h.symm]
      exact hc k hk h b c
    by_cases h₂ : k = i
    · subst k
      rw [Function.update_self, Function.update_of_ne h₁]
      exact (hc j hj h.symm c b).symm
    rw [Function.update_of_ne h₁, Function.update_of_ne h₂]
    exact p.cross j hj k hk h b c
  L x := (p.L x).comp (LinearMap.mulLeft 𝕂 A)
  W := W
  one := hW
  mem j hj b := by
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact ht b
    rw [Function.update_of_ne h]
    exact ho j hj h b

theorem change_value (i : Fin d) (hi : i ∈ Sᶜ) (T : Fin (m i) → Mat) (A : Mat)
    (W : Submodule 𝕂 Mat) (hW ht ho hc) (a : FullIdx m) :
    (p.changeSite i hi T A W hW ht ho hc).value a = p.L (fun j => a j.val)
      (A * (T (a i) * (Sᶜ.erase i).noncommProd (fun j => p.M j (a j))
        (fun j hj t ht' h => p.cross j (Finset.mem_erase.mp hj).2 t
          (Finset.mem_erase.mp ht').2 h _ _))) := by
  erw [value, ← Finset.mul_noncommProd_erase _ hi]
  simp only [changeSite, LinearMap.comp_apply, LinearMap.mulLeft_apply, Function.update_self]
  congr 3
  apply Finset.noncommProd_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Both summands use the same axes as before and the same strictly smaller
matrix space. In the second summand the fixed direction enters the readout,
leaving a scalar multiple of the identity on site i. -/
theorem split (i : Fin d) (hi : i ∈ Sᶜ) (b c : Fin (m i))
    (h : ¬ Commute (p.M i b) (p.M i c)) :
    ∃ u v : SiteSystem 𝕂 m S r, p.value = u.value + v.value ∧ u.W = v.W ∧
      finrank 𝕂 u.W < finrank 𝕂 p.W := by
  obtain ⟨f,hf,hz⟩ := separating_form h
  let W := p.W ⊓ LinearMap.ker f
  have hW : (1 : Mat) ∈ W := ⟨p.one, hz 1 (Commute.one_left _)⟩
  have ho (j) (hj : j ∈ Sᶜ) (hji : j ≠ i) (a : Fin (m j)) : p.M j a ∈ W :=
    ⟨p.mem j hj a, hz _ (p.cross j hj i hi hji a c)⟩
  let T := fun a => p.M i a - f (p.M i a) • p.M i b
  let U := fun a => f (p.M i a) • (1 : Mat)
  have ht (a) : T a ∈ W := by
    refine ⟨p.W.sub_mem (p.mem i hi a) (p.W.smul_mem _ (p.mem i hi b)), ?_⟩
    change f (T a) = 0
    simp [T, hf]
  let u := p.changeSite i hi T 1 W hW ht ho fun j hj h a z =>
    (p.cross i hi j hj h a z).sub_left ((p.cross i hi j hj h b z).smul_left _)
  let v := p.changeSite i hi U (p.M i b) W hW (fun _ => W.smul_mem _ hW) ho
    fun _ _ _ _ _ => (Commute.one_left _).smul_left _
  refine ⟨u, v, ?_, rfl, Submodule.finrank_lt_finrank_of_lt ?_⟩
  · funext a
    unfold u v
    erw [Pi.add_apply, change_value, change_value, value, ← Finset.mul_noncommProd_erase _ hi]
    simp only [T, U, one_mul, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      map_sub, sub_add_cancel]
  · refine lt_of_le_of_ne (show W ≤ p.W from inf_le_left) fun e => ?_
    have hm : p.M i b ∈ u.W := e.symm ▸ p.mem i hi b
    exact one_ne_zero (hf.symm.trans hm.2)

/-- With no nonscalar directions, a single product outside S suffices. -/
theorem scalar_rank (hr : 0 < r) (h : finrank 𝕂 p.W ≤ 1)
    (hs : S.Nonempty) (hm : ∀ i, m i ≤ l) : RankLE (l ^ (S.card-1)) p.value := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have he : Submodule.span 𝕂 {(1 : Mat)} = p.W := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr p.one)
    rwa [finrank_span_singleton (one_ne_zero : (1 : Mat) ≠ 0)]
  have hrepr (i) (b : Fin (m i)) : ∃ z : 𝕂, i ∈ Sᶜ → z • (1 : Mat) = p.M i b := by
    by_cases hi : i ∈ Sᶜ
    · have hm' := p.mem i hi b
      rw [← he, Submodule.mem_span_singleton] at hm'
      exact hm'.imp fun _ hz _ => hz
    · exact ⟨0, fun h => (hi h).elim⟩
  choose z hz using hrepr
  have hprod (a : FullIdx m) (T : Finset (Fin d)) (ht : T ⊆ Sᶜ) :
      T.noncommProd (fun i => p.M i (a i))
        (fun i hi j hj h => p.cross i (ht hi) j (ht hj) h _ _) =
          (∏ i ∈ T, z i (a i)) • (1 : Mat) := by
    induction T using Finset.induction_on with
    | empty => erw [Finset.noncommProd_empty, Finset.prod_empty, one_smul]
    | insert i T hi ih =>
      erw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, ih ((Finset.subset_insert _ _).trans ht),
        Finset.prod_insert hi, ← hz i (a i) (ht (Finset.mem_insert_self _ _)),
        Matrix.smul_mul, one_mul, smul_smul]
  refine (rank_of_separated S hs hm (I := Unit) (fun x _ => p.L x 1) (fun _ => z) ?_).mono
    (by simp)
  intro a
  erw [value, hprod a _ le_rfl, map_smul]
  simp [mul_comm]

/-- If the site matrices commute, the available dimension k bounds the number
of affine generators even when k is smaller than the matrix size r. -/
theorem commuting (hr : 2 ≤ r) (hk : 2 ≤ k) (h : finrank 𝕂 p.W ≤ k)
    (hs : S.Nonempty) (hc : S.card ≤ 2 * (r-1)) (hm : ∀ i, m i ≤ r)
    (ht : ∀ i ∈ Sᶜ, ∀ b c, Commute (p.M i b) (p.M i c)) :
    ∃ q : Presentation r p.value k, q.K = S := by
  have hcomm (i) (hi : i ∈ Sᶜ) (j) (hj : j ∈ Sᶜ) (b c) :
      Commute (p.M i b) (p.M j c) := by
    by_cases e : i = j
    · subst j
      exact ht i hi b c
    exact p.cross i hi j hj e b c
  obtain ⟨B,c₀,c,hB,hM⟩ := affine_generators (by omega : 0 < r) Sᶜ p.M hcomm p.W h p.one p.mem
  refine ⟨⟨hk, hr, S, hs, by omega, hm, B, hB, c₀, c, p.L, fun a => ?_⟩, rfl⟩
  apply congrArg (p.L _)
  exact Finset.noncommProd_congr rfl (fun i hi => hM i hi (a i)) _

/-- Induct on the dimension cap, keeping the readout sites and the matrix size
fixed. The two smaller budgets together fit in the original one. -/
theorem eliminate (hr : 2 ≤ r) (hk : 0 < k) (hkr : k ≤ r) (h : finrank 𝕂 p.W ≤ k)
    (hs : S.Nonempty) (hc : S.card ≤ 2 * (r-1)) (hm : ∀ i, m i ≤ r)
    (hl : ∀ i, m i ≤ l) (P : ℕ → Arr 𝕂 m → Prop)
    (sum : ∀ {a b : ℕ} {X Y}, P a X → P a Y → 2 * a ≤ b → P b (X+Y))
    (scalar : ∀ {X}, RankLE (l ^ (S.card-1)) X → P 1 X)
    (abelian : ∀ {j : ℕ} {X} (q : Presentation r X j), q.K = S → P (count j r) X) :
    P (count k r) p.value := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    by_cases hk' : k = 0
    · subst k
      rw [show count (0+1) r = 1 by simp [count]]
      exact scalar (p.scalar_rank (by omega) h hs hl)
    by_cases ht : ∀ i ∈ Sᶜ, ∀ b c, Commute (p.M i b) (p.M i c)
    · obtain ⟨q,hq⟩ := p.commuting hr (by omega) h hs hc hm ht
      exact abelian q hq
    push Not at ht
    obtain ⟨i,hi,b,c,hbc⟩ := ht
    obtain ⟨u,v,he,hv,hu⟩ := p.split i hi b c hbc
    rw [he]
    have hku : finrank 𝕂 u.W ≤ k := by omega
    have hkv : finrank 𝕂 v.W ≤ k := hv ▸ hku
    exact sum (ih u (by omega) (by omega) hku) (ih v (by omega) (by omega) hkv)
      (count_variable_double (by omega) (by omega))

/-- The ordinary count for a dimension cap k, given the commuting case. -/
theorem ordinaryAt (hr : 2 ≤ r) (hk : 0 < k) (hkr : k ≤ r) (h : finrank 𝕂 p.W ≤ k)
    (hs : S.Nonempty) (hc : S.card ≤ 2 * (r-1)) (hm : ∀ i, m i ≤ r)
    (hl : ∀ i, m i ≤ l)
    (leaf : ∀ {j} {X : Arr 𝕂 m} (q : Presentation r X j),
      RankLE (l ^ (q.K.card-1) * (q.Kᶜ.card+1) * count j r) X) :
    RankLE (l ^ (S.card-1) * (Sᶜ.card+1) * count k r) p.value := by
  apply p.eliminate hr hk hkr h hs hc hm hl
    (fun n => RankLE (l ^ (S.card-1) * (Sᶜ.card+1) * n))
  · intro a b X Y hx hy he
    apply (hx.add hy).mono
    rw [← Nat.mul_add, ← two_mul]
    exact Nat.mul_le_mul_left _ he
  · intro X hx
    rw [Nat.mul_one]
    exact hx.mono (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · intro j X q hq
    rw [← hq]
    exact leaf q

theorem ordinaryRealAt (q : SiteSystem ℝ m S r) (hr : 2 ≤ r) (hk : 0 < k)
    (hkr : k ≤ r) (h : finrank ℝ q.W ≤ k)
    (hs : S.Nonempty) (hc : S.card ≤ 2 * (r-1)) (hm : ∀ i, m i ≤ r)
    (hl : ∀ i, m i ≤ l) :
    RankLE (l ^ (S.card-1) * (Sᶜ.card+1) * count k r) q.value :=
  q.ordinaryAt hr hk hkr h hs hc hm hl (fun u => u.ordinaryRealAt hl)

theorem ordinaryComplexAt (q : SiteSystem ℂ m S r) (hr : 2 ≤ r) (hk : 0 < k)
    (hkr : k ≤ r) (h : finrank ℂ q.W ≤ k)
    (hs : S.Nonempty) (hc : S.card ≤ 2 * (r-1)) (hm : ∀ i, m i ≤ r)
    (hl : ∀ i, m i ≤ l) :
    RankLE (l ^ (S.card-1) * (Sᶜ.card+1) * count k r) q.value :=
  q.ordinaryAt hr hk hkr h hs hc hm hl (fun u => u.ordinaryComplexAt hl)

theorem ordinary (hr : 2 ≤ r) (h : finrank 𝕂 p.W ≤ r)
    (hs : S.Nonempty) (hc : S.card ≤ 2 * (r-1)) (hm : ∀ i, m i ≤ r)
    (hl : ∀ i, m i ≤ l)
    (leaf : ∀ {k} {X : Arr 𝕂 m} (q : Presentation r X k),
      RankLE (l ^ (q.K.card-1) * (q.Kᶜ.card+1) * count k r) X) :
    RankLE (l ^ (S.card-1) * (Sᶜ.card+1) * count r r) p.value :=
  p.ordinaryAt hr (by omega) le_rfl h hs hc hm hl leaf

theorem borderAt (q : SiteSystem ℂ m S r) (hr : 2 ≤ r) (hk : 0 < k)
    (hkr : k ≤ r) (h : finrank ℂ q.W ≤ k)
    (hs : S.Nonempty) (hc : S.card ≤ 2 * (r-1)) (hm : ∀ i, m i ≤ r)
    (hl : ∀ i, m i ≤ l) :
    BorderRankLE (l ^ (S.card-1) * count k r) q.value := by
  apply q.eliminate hr hk hkr h hs hc hm hl (fun n => BorderRankLE (l ^ (S.card-1) * n))
  · intro a b X Y hx hy he
    apply (hx.add hy).mono
    rw [← Nat.mul_add, ← two_mul]
    exact Nat.mul_le_mul_left _ he
  · intro X hx
    rw [Nat.mul_one]
    exact hx.border
  · intro j X p hp
    rw [← hp]
    exact p.border hl

theorem border (q : SiteSystem ℂ m S r) (hr : 2 ≤ r) (h : finrank ℂ q.W ≤ r)
    (hs : S.Nonempty) (hc : S.card ≤ 2 * (r-1)) (hm : ∀ i, m i ≤ r)
    (hl : ∀ i, m i ≤ l) :
    BorderRankLE (l ^ (S.card-1) * count r r) q.value :=
  q.borderAt hr (by omega) le_rfl h hs hc hm hl

end SiteSystem

/-- The pivot alone determines the readout sites, even before all
noncommuting choices have been eliminated. -/
theorem Pivot.siteSystem {𝕂 : Type} [NontriviallyNormedField 𝕂] {d r : ℕ}
    {m : Fin d → ℕ} {X : Arr 𝕂 m} (p : Pivot X r) (hr : 2 ≤ r) (hX : AllCuts r X) :
    ∃ q : SiteSystem 𝕂 m (p.P ∪ p.Q) r, q.value = X ∧ finrank 𝕂 q.W ≤ r ∧
      (p.P ∪ p.Q).Nonempty ∧ (p.P ∪ p.Q).card ≤ 2 * (r-1) := by
  have hr' : 0 < r := by omega
  obtain ⟨W, hw, hmem⟩ := p.F_space hX
  have h1 : (1 : Square r 𝕂) ∈ W := p.F_base ▸ hmem p.w
  obtain ⟨L, hL⟩ := p.separate_readout hX hr' (Finset.empty_subset _) (p.P ∪ p.Q) (by simp)
  refine ⟨⟨p.site, p.site_commute hX hr', L, W, h1, fun _ _ _ => hmem _⟩, ?_, hw,
    (p.P_nonempty hr).mono Finset.subset_union_left, ?_⟩
  · funext a
    rw [hL a]
    apply congrArg (L _)
    exact (p.F_product hX a (show (p.P ∪ p.Q)ᶜ ⊆ p.G from le_rfl)
      (fun i => p.site i (a i)) (fun _ _ => rfl) _).symm
  · have := Nat.add_le_add p.hP p.hQ
    exact (Finset.card_union_le _ _).trans (by omega)

end FlatteningBorderRank
end
end
