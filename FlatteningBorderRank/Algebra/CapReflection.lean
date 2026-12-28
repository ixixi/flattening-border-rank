module

public import FlatteningBorderRank.Algebra.CapCritical

/-! # Centering and parity of the minimizing branch -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Finset Filter Topology

open CapOpt
variable {k d : ℕ} {X : ℝ → CapVars k}

theorem capQ_flip (d : ℕ) (x : CapVars k) :
    capQ d k (capFlip k x) = capQ d k x := by
  have hh (n : ℕ) : ((-1:ℝ)^n)^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  simp [capQ, capFlip, mul_pow, hh]

theorem capRows_flip (hk : 2 ≤ k) (d : ℕ) (t : ℝ) {x : CapVars k}
    (hi : Function.Injective x.1) :
    capRows d k (-t) (capFlip k x) = capRows d k t x := by
  unfold capRows
  rw [funext (capG_flip hk d t hi)]

theorem capRows_rev (hk : 2 ≤ k) (d : ℕ) (t : ℝ) {x : CapVars k}
    (hi : Function.Injective x.1) (hz : capRows d k t x = 0) :
    capRows d k (-t) (capRev k x) = 0 := by
  obtain ⟨h₁,h₂⟩ := (capReduce_zero _).mp hz
  apply (capReduce_zero _).mpr
  constructor
  · intro he
    simp only [capG_rev hk d t hi]
    exact (Equiv.sum_comp Fin.revPerm (capG d k t x)).trans (h₁ he)
  · intro he i hi'
    rw [capG_rev hk d t hi]
    exact h₂ he i.rev ((capActive_rev i).mpr hi')

def capCost (d k : ℕ) (t : ℝ) (x : CapVars k) : ℝ :=
  capQ d k x + t^2 * capL d k t x

/-- The comparison here uses only the retained constraints. This lets
us apply it to the solution of the relaxed two-node system. -/
structure CapLocal (d k : ℕ) (X : ℝ → CapVars k) : Prop where
  analytic : AnalyticAt ℝ X 0
  base : X 0 = (optNodes k,0)
  rows : ∀ᶠ t in 𝓝 (0:ℝ), capRows d k t (X t) = 0
  strict : ∀ᶠ z : ℝ × CapVars k in 𝓝 (0,optNodes k,0), z.1 ≠ 0 →
    (∀ i, 0 ≤ capRows d k z.1 z.2 i) → z.2 ≠ X z.1 →
    capCost d k z.1 (X z.1) < capCost d k z.1 z.2

theorem CapLocal.limit (h : CapLocal d k X) :
    Tendsto X (𝓝 0) (𝓝 (optNodes k,0)) := by
  rw [← h.base]
  exact h.analytic.continuousAt

theorem CapLocal.injective (h : CapLocal d k X) (hk : 2 ≤ k) :
    ∀ᶠ t in 𝓝 (0:ℝ), Function.Injective (X t).1 :=
  h.limit.fst_nhds.eventually (cap_injective_nhds (nodeSet_strict (optNodes_mem hk)).injective)

theorem CapLocal.centered (h : CapLocal d k X) (hk : 2 ≤ k) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∑ i, (X t).1 i = 0 := by
  let C := fun x : CapVars k => (capCenter x.1, x.2)
  have hc : Continuous C := by unfold C capCenter; fun_prop
  have hx : C (optNodes k,0) = (optNodes k,0) := by
    simp [C,capCenter_eq (optNodes_mem hk).2.1]
  have ht := (hc.tendsto _).comp h.limit
  rw [hx] at ht
  filter_upwards [(tendsto_id.prodMk_nhds ht).eventually h.strict,h.rows] with t hs hr
  by_cases he : t = 0
  · rw [he,h.base]
    exact (optNodes_mem hk).2.1
  have hrow : capRows d k t (C (X t)) = 0 := by
    unfold capRows C
    rw [funext (capG_center hk d t (X t))]
    exact hr
  have hx' : C (X t) = X t := by
    by_contra hn
    have hv : capCost d k t (X t) < capCost d k t (C (X t)) :=
      hs he (fun i => (congrFun hrow i).ge) hn
    have hq : capQ d k (C (X t)) = capQ d k (X t) := rfl
    rw [capCost,capCost,hq] at hv
    have hl : capL d k t (C (X t)) ≤ capL d k t (X t) := by
      unfold C
      rw [capL_center hk]
      exact sub_le_self _ (by positivity)
    exact hv.not_ge (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (sq_nonneg _)))
  exact (congrArg (fun y : CapVars k => ∑ i, y.1 i) hx').symm.trans
    (capCenter_sum hk _)

theorem CapLocal.transport (h : CapLocal d k X) (hk : 2 ≤ k)
    {T : CapVars k → CapVars k} (hc : Continuous T)
    (hb : T (optNodes k,0) = (optNodes k,0))
    (hs : ∀ t (x : CapVars k), Function.Injective x.1 → capRows d k t x = 0 →
      capRows d k (-t) (T x) = 0 ∧ capCost d k (-t) (T x) = capCost d k t x) :
    ∀ᶠ t in 𝓝 (0:ℝ), T (X t) = X (-t) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  have ht := (hc.tendsto _).comp h.limit
  rw [hb] at ht
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), T (X t) = X (-t) ∨
      capCost d k (-t) (X (-t)) < capCost d k t (X t) := by
    filter_upwards [(hn.prodMk_nhds ht).eventually h.strict, h.injective hk,h.rows]
      with t he hi hr
    by_cases hz : t = 0
    · left
      simp [hz,h.base,hb]
    obtain ⟨hm,ha⟩ := hs t (X t) hi hr
    by_cases hn' : T (X t) = X (-t)
    · exact Or.inl hn'
    right
    rw [← ha]
    exact he (neg_ne_zero.mpr hz) (fun i => (congrFun hm i).ge) hn'
  filter_upwards [hv,hn.eventually hv,hn.eventually (h.injective hk),hn.eventually h.rows]
    with t he he' hi hr
  rw [neg_neg] at he'
  rcases he with h0 | h0
  · exact h0
  rcases he' with h1 | h1
  · have hm := (hs (-t) (X (-t)) hi hr).2
    rw [h1,neg_neg] at hm
    exact (h0.ne hm.symm).elim
  exact (not_lt_of_ge h0.le h1).elim

theorem CapLocal.parity (h : CapLocal d k X) (hk : 2 ≤ k) :
    ∀ᶠ t in 𝓝 (0:ℝ), X (-t) = X t ∧ capFlip k (X t) = X t ∧
      capRev k (X t) = X t ∧ (X t).2.2 = 0 := by
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), capFlip k (X t) = X (-t) := by
    apply h.transport hk (by unfold capFlip; fun_prop) (by ext <;> simp [capFlip])
    intro t x hi hz
    rw [capRows_flip hk d t hi, hz, capCost, capCost, capQ_flip, neg_sq, capL_flip hk d t hi]
    exact ⟨rfl,rfl⟩
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), capRev k (X t) = X (-t) := by
    apply h.transport hk (by unfold capRev; fun_prop)
      (by ext <;> simp [capRev,optNodes_symm hk])
    intro t x hi hz
    refine ⟨capRows_rev hk d t hi hz,?_⟩
    rw [capCost, capCost, neg_sq, capL_rev hk d t hi]
    rfl
  filter_upwards [hf,hr] with t h₁ h₂
  have he : X (-t) = X t := Prod.ext (by rw [← h₁]; rfl) (by rw [← h₂]; rfl)
  have hz : -(X t).2.2 = (X t).2.2 := congrArg (fun x : CapVars k => x.2.2) (h₁.trans he)
  exact ⟨he,h₁.trans he,h₂.trans he,by linarith⟩

/-- For two terms the sum constraint is zero and reflection makes its
two summands equal. In all other cases the retained rows are precisely
the interior constraints. -/
theorem CapLocal.activity (h : CapLocal d k X) (hk : 2 ≤ k) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, if capActive i then capG d k t (X t) i = 0
      else 0 < capG d k t (X t) i := by
  apply eventually_all.mpr
  intro i
  by_cases hi : capActive i
  · simp only [hi, ite_true]
    filter_upwards [h.rows,h.parity hk,h.injective hk] with t hr hp hj
    obtain ⟨h₁,h₂⟩ := (capReduce_zero _).mp hr
    by_cases htwo : k = 2
    · have he (j : Fin k) : capG d k t (X t) j = capG d k t (X t) j.rev := by
        rw [← capG_flip hk d t hj j, ← capG_rev hk d t hj j, hp.2.1, hp.2.2.1]
      subst k
      specialize h₁ rfl
      rw [Fin.sum_univ_two] at h₁
      have hv : capG d 2 t (X t) 0 = capG d 2 t (X t) 1 := he 0
      fin_cases i <;> simp <;> linarith
    exact h₂ htwo i hi
  · simp only [hi, ite_false]
    have ha := capG_analytic (x := (optNodes k,0)) d 0
      (nodeSet_strict (optNodes_mem hk)).injective (by simp) i
    exact (ha.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds h.limit)).eventually
      (lt_mem_nhds ((capG_base hk d i).2 hi))

end FlatteningBorderRank.RealExample
end
end
