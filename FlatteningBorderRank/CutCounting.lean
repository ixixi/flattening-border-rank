module

public import FlatteningBorderRank.LocalLower

/-! # How many coordinates can vary freely under prefix rank constraints?

Choose spanning rows among extensions of the previous prefix list.
The list lengths can vary, with a single row at each end. The selected
positions have fixed transition coefficients even when rows are redundant.
A finite union of polynomial images suffices, with no genericity assumption.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.LocalLower
open SimApprox MvPolynomial

variable {d n r k : ℕ} {q : ℕ → ℕ} {m : Fin d → ℕ}

/-- The left summand indexes the rows to retain. -/
abbrev RowChoice (p n r : ℕ) :=
  (Fin p × Fin n) ≃ Fin r ⊕ Fin (p*n-r)

/-- Select exactly r rows spanning the row space, padding the index set as needed. -/
theorem spanning_rows {p : ℕ} {J : Type} [Fintype J] (hn : r ≤ p * n)
    (M : Matrix (Fin p × Fin n) J ℂ) (hM : M.rank ≤ r) :
    ∃ (e : RowChoice p n r) (c : Fin (p*n-r) × Fin r → ℂ), ∀ l a,
      M (e.symm (.inr l)) a = ∑ t, c (l,t) * M (e.symm (.inl t)) a := by
  classical
  obtain ⟨κ, b, hb, he, hi⟩ := exists_linearIndependent' ℂ M.row
  let _ := Fintype.ofInjective b hb
  have hc : (Finset.univ.image b).card ≤ r := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ,
      ← finrank_span_eq_card hi, he, M.finrank_span_range_row]
    exact hM
  have hc' : r ≤ Fintype.card (Fin p × Fin n) := by
    simpa using hn
  obtain ⟨S,hbS,_,hS⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hc
    (by rwa [Finset.card_univ])
  have h₁ : Fintype.card {x // x ∈ S} = r := by simpa using hS
  have h₂ : Fintype.card {x // x ∉ S} = p*n-r := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ S), h₁, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  let e : RowChoice p n r := (Equiv.sumCompl (fun x => x ∈ S)).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq h₁) (Fintype.equivFinOfCardEq h₂))
  let V (t : Fin r) := M.row (e.symm (.inl t))
  have hspan : Submodule.span ℂ (Set.range M.row) ≤ Submodule.span ℂ (Set.range V) := by
    rw [← he]
    apply Submodule.span_mono
    rintro _ ⟨u,rfl⟩
    let z : {x // x ∈ S} := ⟨b u, hbS (Finset.mem_image_of_mem b (Finset.mem_univ _))⟩
    refine ⟨Fintype.equivFinOfCardEq h₁ z, ?_⟩
    simp [V, e, z]
  have rep (l) := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (hspan (Submodule.subset_span (Set.mem_range_self (e.symm (.inr l)))))
  choose c hc using rep
  refine ⟨e, Function.uncurry c, fun l a => ?_⟩
  simpa [Finset.sum_apply,V] using congrFun (hc l).symm a

def prefixSet (d j : ℕ) : Finset (Fin d) := Finset.univ.filter (fun i => i.val < j)

def PrefixRanks (r : ℕ) (Y : Arr ℂ m) : Prop :=
  ∀ j : ℕ, j ≤ d → (flat (prefixSet d j) Y).rank ≤ r

/-- A possibly different rank cap for each prefix, including both ends. -/
def PrefixBounds (q : ℕ → ℕ) (Y : Arr ℂ m) : Prop :=
  ∀ j : ℕ, j ≤ d → (flat (prefixSet d j) Y).rank ≤ q j

/-- Intersect a uniform cap with both side sizes before selecting rows. -/
def prefixCap (r : ℕ) (m : Fin d → ℕ) (j : ℕ) : ℕ :=
  min r (min (∏ i ∈ prefixSet d j, m i) (∏ i ∈ (prefixSet d j)ᶜ, m i))

theorem prefixCap_eq (r : ℕ) (m : Fin d → ℕ) (j : ℕ) :
    prefixCap r m j = min r (min (Fintype.card (Coord m (prefixSet d j)))
      (Fintype.card (Coord m (prefixSet d j)ᶜ))) := by
  have aux (S : Finset (Fin d)) : Fintype.card (Coord m S) = ∏ i ∈ S, m i := by
    rw [Finset.prod_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)]
    simp only [Coord, Fintype.card_pi, Fintype.card_fin]
    infer_instance
  rw [aux,aux]
  rfl

theorem prefixCap_iff (r : ℕ) (Y : Arr ℂ m) :
    PrefixBounds (prefixCap r m) Y ↔ PrefixRanks r Y := by
  constructor
  · intro h j hj
    exact (h j hj).trans (min_le_left _ _)
  intro h j hj
  rw [prefixCap_eq]
  exact le_min (h j hj) (le_min (Matrix.rank_le_card_height _) (Matrix.rank_le_card_width _))

theorem prefixCap_ends (hr : 1 ≤ r) (hm : ∀ i, 1 ≤ m i) :
    prefixCap r m 0 = 1 ∧ prefixCap r m d = 1 ∧
      ∀ j, 1 ≤ prefixCap r m j ∧ prefixCap r m j ≤ r := by
  have hp (S : Finset (Fin d)) : 0 < ∏ i ∈ S, m i := Finset.prod_pos (fun i _ => hm i)
  have bounds (j : ℕ) : 1 ≤ prefixCap r m j ∧ prefixCap r m j ≤ r :=
    ⟨le_min hr (le_min (hp _) (hp _)), min_le_left _ _⟩
  refine ⟨le_antisymm ?_ (bounds 0).1, le_antisymm ?_ (bounds d).1, bounds⟩
  · simp [prefixCap,prefixSet]
  · have hd : prefixSet d d = Finset.univ := by ext i; simp [prefixSet]
    simp [prefixCap, hd]

theorem prefixCap_step (r : ℕ) (hm : ∀ i, 1 ≤ m i) (i : Fin d) :
    prefixCap r m (i.val+1) ≤ prefixCap r m i.val * m i ∧
    prefixCap r m i.val ≤ prefixCap r m (i.val+1) * m i := by
  have hl : prefixSet d (i.val+1) = insert i (prefixSet d i.val) := by
    ext j
    simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    omega
  have hr : (prefixSet d i.val)ᶜ = insert i (prefixSet d (i.val+1))ᶜ := by
    ext j
    simp only [prefixSet,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert]
    omega
  have hl' := Finset.prod_insert (f := m) (show i ∉ prefixSet d i.val by simp [prefixSet])
  have hr' := Finset.prod_insert (f := m)
    (show i ∉ (prefixSet d (i.val+1))ᶜ by simp [prefixSet])
  rw [← hl] at hl'
  rw [← hr] at hr'
  have grow (a : ℕ) : a ≤ a * m i := by simpa using Nat.mul_le_mul_left a (hm i)
  have twice (a : ℕ) : a ≤ m i * a * m i := by
    rw [mul_comm (m i)]
    exact (grow a).trans (grow _)
  simp only [prefixCap, hl', hr', min_mul_of_nonneg _ _ (Nat.zero_le _)]
  constructor
  · refine le_min ((min_le_left _ _).trans (grow r)) (le_min ?_ ?_)
    · rw [mul_comm _ (m i)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (twice _))
  · refine le_min ((min_le_left _ _).trans (grow r)) (le_min ?_ ?_)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (twice _))
    · rw [mul_comm _ (m i)]
      exact (min_le_right _ _).trans (min_le_right _ _)

/-- Hold a prefix fixed and evaluate the remaining row on the suffix of a. -/
def residual (Y : Arr ℂ m) (j : ℕ) (u a : FullIdx m) : ℂ :=
  Y fun i => if i.val < j then u i else a i

theorem residual_rank {I : Type} [Fintype I] {Y : Arr ℂ m}
    (hY : PrefixBounds q Y) {j : ℕ} (hj : j ≤ d) (u : I → FullIdx m) :
    (Matrix.of fun t a => residual Y j (u t) a).rank ≤ q j := by
  let S := prefixSet d j
  let left (t : I) : Coord m S := fun i => u t i.val
  let right (a : FullIdx m) : Coord m Sᶜ := fun i => a i.val
  have hh : (flat S Y).submatrix left right = Matrix.of fun t a => residual Y j (u t) a := by
    ext t a
    simp only [Matrix.submatrix_apply, Matrix.of_apply, residual, flat]
    apply congrArg Y
    funext l
    by_cases h : l.val < j <;> simp [S, prefixSet, h,left,right]
  rw [← hh]
  exact ((flat S Y).rank_submatrix_le left right).trans (hY j hj)

theorem residual_step (Y : Arr ℂ m) (i : Fin d) (u a : FullIdx m) :
    residual Y i.val u a =
      residual Y (i.val+1) (Function.update u i (a i)) a := by
  apply congrArg Y
  funext j
  by_cases h : j = i
  · subst j
    simp
  have : j.val ≠ i.val := fun e => h (Fin.ext e)
  simp only [Function.update_of_ne h]
  split_ifs <;> first | rfl | omega

def suffixSize (m : Fin d → ℕ) (j : ℕ) : ℕ :=
  ∑ i, if j ≤ i.val then m i else 0

theorem suffix_step (m : Fin d → ℕ) (i : Fin d) :
    suffixSize m i.val = suffixSize m (i.val + 1) + m i := by
  have he (l : Fin d) :
      (if i.val ≤ l.val then m l else 0) =
      (if i.val + 1 ≤ l.val then m l else 0) + (if i = l then m l else 0) := by
    split_ifs <;> omega
  simp only [suffixSize, he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- Number of free transition coefficients from a list of length q i. -/
def rowCost (m : Fin d → ℕ) (q : ℕ → ℕ) (i : Fin d) : ℕ :=
  (q i.val * m i - q (i.val+1)) * q (i.val+1)

/-- Budget for a prescribed list of upper bounds, including one terminal scalar. -/
def profileCost (m : Fin d → ℕ) (q : ℕ → ℕ) : ℕ :=
  1 + ∑ i, rowCost m q i

theorem rowCost_bound {p s : ℕ} (hn : 1 ≤ n) (hp : p ≤ r) (hs : s ≤ r)
    (h : s ≤ p * n) :
    2 * ((p * n - s) * s) + s^2 ≤ 2 * ((n-1)*r^2) + p^2 := by
  have ha : (n-1)*(p*s) ≤ (n-1)*r^2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hs)
  have hb : (p*n - s) * s + s*s = p*n*s := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h]
  have hc : (n-1)*(p*s) + p*s = p*n*s := by
    calc
      _ = (n-1+1)*(p*s) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hn]; ring
  have hd : 2*p*s ≤ p^2+s^2 := by
    have ht := sq_nonneg ((p:ℤ) - s)
    zify
    nlinarith
  nlinarith only [ha,hb,hc,hd]

/-- The squared lengths telescope since the first and last lists have length one. -/
theorem profile_bound (hm : ∀ i, 1 ≤ m i) (h0 : q 0 = 1) (hd : q d = 1)
    (hq : ∀ j, j ≤ d → q j ≤ r) (hs : ∀ i : Fin d, q (i.val+1) ≤ q i.val * m i) :
    profileCost m q ≤ 1 + (∑ i, (m i - 1)) * r^2 := by
  have aux (j : ℕ) (hj : j ≤ d) :
      2 * suffixSize (rowCost m q) j + q d ^ 2 ≤
        2 * (suffixSize (fun i => m i - 1) j * r^2) + q j ^ 2 := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have hh (i : Fin d) : ¬ d ≤ i.val := by omega
      simp [suffixSize, hh]
    | of_succ j hj ih =>
      let i : Fin d := ⟨j,hj⟩
      have h : 2 * rowCost m q i + q (j+1)^2 ≤
          2 * ((m i - 1) * r^2) + q j^2 :=
        rowCost_bound (hm i) (hq j (by omega)) (hq _ hj) (hs i)
      rw [show suffixSize (rowCost m q) j = _ from suffix_step _ i,
        show suffixSize (fun i => m i - 1) j = _ from suffix_step _ i]
      simp only [i] at *
      nlinarith only [h,ih]
  have h := aux 0 (Nat.zero_le _)
  simp [suffixSize,h0,hd] at h
  simpa [profileCost] using h

/-- Any list of q j residual rows can be parametrized together.
The row choices are discrete. Only the polynomial variables are counted. -/
theorem residual_charts (hd : q d = 1)
    (hs : ∀ i : Fin d, q (i.val+1) ≤ q i.val * m i) {j : ℕ} (hj : j ≤ d) :
    ∃ (ι σ : Type) (_ : Fintype ι) (_ : Fintype σ)
      (g : ι → Fin (q j) → FullIdx m → MvPolynomial σ ℂ),
      Fintype.card σ = 1 + suffixSize (rowCost m q) j ∧
      ∀ Y : Arr ℂ m, PrefixBounds q Y → ∀ u : Fin (q j) → FullIdx m,
        ∃ b x, ∀ t a, residual Y j (u t) a = eval x (g b t a) := by
  classical
  induction hj using Nat.decreasingInduction with
  | self =>
    refine ⟨Unit, Fin (q d), inferInstance, inferInstance, fun _ t _ => X t, ?_,
      fun Y _ u => ⟨(), fun t => Y (u t), fun t a => ?_⟩⟩
    · have hh (i : Fin d) : ¬ d ≤ i.val := by omega
      simp [suffixSize, hh, hd]
    · simp [residual]
  | of_succ j hj ih =>
    let i : Fin d := ⟨j,hj⟩
    obtain ⟨ι,σ,hι,hσ,g,hg,hy⟩ := ih
    let L := Fin (q j * m i - q (j+1))
    let A := RowChoice (q j) (m i) (q (j+1))
    let f (b : A × ι) (a : FullIdx m) (s : Fin (q (j+1)) ⊕ L) :
        MvPolynomial (σ ⊕ L × Fin (q (j+1))) ℂ :=
      Sum.elim (fun l => rename Sum.inl (g b.2 l a))
        (fun l => ∑ t, X (Sum.inr (l,t)) * rename Sum.inl (g b.2 t a)) s
    refine ⟨A × ι, σ ⊕ L × Fin (q (j+1)), inferInstance, inferInstance,
      fun b t a => f b a (b.1 (t, a i)), ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_prod, hg, Fintype.card_fin,
        Fintype.card_fin, show suffixSize (rowCost m q) j = _ from suffix_step _ i,
        Nat.add_assoc]
      rfl
    intro Y hY u
    let v (l : Fin (q j) × Fin (m i)) := Function.update (u l.1) i l.2
    obtain ⟨e,c,hc⟩ := spanning_rows (hs i) _ (residual_rank hY (j := j+1) hj v)
    obtain ⟨b,x,hx⟩ := hy Y hY (fun t => v (e.symm (.inl t)))
    refine ⟨(e,b), Sum.elim x c, fun t a => ?_⟩
    have step (l : Fin (q (j+1)) ⊕ L) : residual Y (j+1) (v (e.symm l)) a =
        eval (Sum.elim x c) (f (e,b) a l) := by
      cases l with
      | inl t =>
        simp only [f, Sum.elim_inl, eval_rename]
        exact hx t a
      | inr l =>
        have he := hc l a
        simp only [Matrix.of_apply] at he
        rw [he]
        simp only [f, Sum.elim_inr, map_sum, map_mul, eval_X, eval_rename]
        exact Finset.sum_congr rfl fun t _ => congrArg (c (l,t) * ·) (hx t a)
    have he := step (e (t,a i))
    rw [Equiv.symm_apply_apply] at he
    exact (residual_step Y i (u t) a).trans he

/-- A common polynomial relation for nonuniform prefix rank constraints. -/
theorem profile_relation (hm : ∀ i, 1 ≤ m i) (h0 : q 0 = 1) (hd : q d = 1)
    (hs : ∀ i : Fin d, q (i.val+1) ≤ q i.val * m i)
    {U : Finset (FullIdx m)} (hU : profileCost m q < U.card) :
    ∃ p : MvPolynomial U ℂ, p ≠ 0 ∧ ∀ Y : Arr ℂ m, PrefixBounds q Y →
      eval (fun a : U => Y a.val) p = 0 := by
  classical
  obtain ⟨ι,σ,hι,hσ,g,hg,hy⟩ := residual_charts hd hs (Nat.zero_le _)
  let t : Fin (q 0) := ⟨0,by omega⟩
  have hc : Fintype.card σ < Fintype.card U := by
    simpa [hg,suffixSize,profileCost] using hU
  choose p hp he using fun b : ι => Cube.relation (fun a : U => g b t a.val) hc
  refine ⟨∏ b, p b, Finset.prod_ne_zero_iff.mpr (fun b _ => hp b), fun Y hY => ?_⟩
  obtain ⟨b,x,hx⟩ := hy Y hY (fun _ i => ⟨0,hm i⟩)
  have hval (a : U) : aeval x (g b t a.val) = Y a.val := by
    simpa [residual] using (hx t a.val).symm
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
  change aeval (fun a : U => Y a.val) (p b) = 0
  rw [← funext hval, ← comp_aeval_apply, he b, map_zero]

/-- Free coordinates need only allow every assignment of nonnegative integers.
Entries off U may depend arbitrarily on that assignment. -/
theorem profile_count (hm : ∀ i, 1 ≤ m i) (h0 : q 0 = 1) (hd : q d = 1)
    (hs : ∀ i : Fin d, q (i.val+1) ≤ q i.val * m i) {U : Finset (FullIdx m)}
    (h : ∀ x : U → ℕ, ∃ Y : Arr ℂ m, PrefixBounds q Y ∧ ∀ a : U, Y a.val = x a) :
    U.card ≤ profileCost m q := by
  by_contra! hU
  obtain ⟨p,hp,he⟩ := profile_relation hm h0 hd hs hU
  obtain ⟨x,hx⟩ := nonzero_on_grid hp
  obtain ⟨Y,hY,hy⟩ := h x
  exact hx (by rw [← funext hy]; exact he Y hY)

/-- The two side sizes may lower the budget below the uniform estimate. -/
theorem prefix_budget (hr : 1 ≤ r) (hm : ∀ i, 1 ≤ m i) :
    profileCost m (prefixCap r m) ≤ 1 + (∑ i, (m i - 1)) * r^2 := by
  obtain ⟨h0,hd,hq⟩ := prefixCap_ends hr hm
  exact profile_bound hm h0 hd (fun j _ => (hq j).2) (fun i => (prefixCap_step r hm i).1)

/-- A polynomial relation on all arrays with prefix ranks at most r. -/
theorem prefix_relation (hr : 1 ≤ r) (hm : ∀ i, 1 ≤ m i)
    {U : Finset (FullIdx m)} (hU : 1 + (∑ i, (m i - 1)) * r^2 < U.card) :
    ∃ p : MvPolynomial U ℂ, p ≠ 0 ∧ ∀ Y : Arr ℂ m, PrefixRanks r Y →
      eval (fun a : U => Y a.val) p = 0 := by
  obtain ⟨h0,hd,_⟩ := prefixCap_ends hr hm
  obtain ⟨p,hp,he⟩ := profile_relation hm h0 hd (fun i => (prefixCap_step r hm i).1)
    ((prefix_budget hr hm).trans_lt hU)
  exact ⟨p,hp,fun Y hY => he Y ((prefixCap_iff r Y).mpr hY)⟩

theorem prefix_profile_count (hr : 1 ≤ r) (hm : ∀ i, 1 ≤ m i) {U : Finset (FullIdx m)}
    (h : ∀ x : U → ℕ, ∃ Y : Arr ℂ m, PrefixRanks r Y ∧ ∀ a : U, Y a.val = x a) :
    U.card ≤ profileCost m (prefixCap r m) := by
  obtain ⟨h0,hd,_⟩ := prefixCap_ends hr hm
  refine profile_count hm h0 hd (fun i => (prefixCap_step r hm i).1) ?_
  intro x
  obtain ⟨Y,hY,hy⟩ := h x
  exact ⟨Y,(prefixCap_iff r Y).mpr hY,hy⟩

theorem prefix_count (hr : 1 ≤ r) (hm : ∀ i, 1 ≤ m i) {U : Finset (FullIdx m)}
    (h : ∀ x : U → ℕ, ∃ Y : Arr ℂ m, PrefixRanks r Y ∧ ∀ a : U, Y a.val = x a) :
    U.card ≤ 1 + (∑ i, (m i - 1)) * r^2 :=
  (prefix_profile_count hr hm h).trans (prefix_budget hr hm)

/-- The normalized parameter count can only exclude budgets strictly below r². -/
theorem counting_limit (hr : 1 ≤ r) (hm : ∀ i, 1 ≤ m i) {U : Finset (FullIdx m)}
    (h : ∀ x : U → ℕ, ∃ Y : Arr ℂ m, PrefixRanks r Y ∧ ∀ a : U, Y a.val = x a)
    (hk : k * ((∑ i, (m i - 1)) + 1) < U.card) : k < r^2 := by
  have hc := hk.trans_le (prefix_count hr hm h)
  by_contra! hn
  have hmul := Nat.mul_le_mul_right ((∑ i, (m i - 1)) + 1) hn
  nlinarith

theorem uniform_count (hr : 1 ≤ r) (hn : 1 ≤ n)
    {U : Finset (Fin d → Fin n)}
    (h : ∀ x : U → ℕ, ∃ Y : Arr ℂ (format d n),
      AllCuts r Y ∧ ∀ a : U, Y a.val = x a) :
    U.card ≤ 1 + d*(n-1)*r^2 ∧ ∀ k : ℕ, k * (d*(n-1)+1) < U.card → k < r^2 := by
  have hx : ∀ x : U → ℕ, ∃ Y : Arr ℂ (format d n),
      PrefixRanks r Y ∧ ∀ a : U, Y a.val = x a := by
    intro x
    obtain ⟨Y,hY,hy⟩ := h x
    exact ⟨Y,fun j _ => hY (prefixSet d j),hy⟩
  constructor
  · simpa [format] using prefix_count hr (m := format d n) (fun _ => hn) hx
  intro k hk
  exact counting_limit hr (m := format d n) (fun _ => hn) hx (by simpa [format] using hk)

/-- For the eight-qubit format used at r = 10, this count can certify at most 25. -/
theorem eight_qubit_count :
    profileCost (format 8 2) (prefixCap 10 (format 8 2)) = 220 ∧
    ∀ U : Finset (Fin 8 → Fin 2),
      (∀ x : U → ℕ, ∃ Y : Arr ℂ (format 8 2),
        PrefixRanks 10 Y ∧ ∀ a : U, Y a.val = x a) →
        U.card ≤ 220 ∧ ∀ k : ℕ, k*9 < U.card → k+1 ≤ 25 := by
  have he : profileCost (format 8 2) (prefixCap 10 (format 8 2)) = 220 := by
    decide +kernel
  refine ⟨he, fun U h => ?_⟩
  have hc := prefix_profile_count (r := 10) (m := format 8 2) (by decide)
    (by intro i; exact Nat.le_succ 1) h
  rw [he] at hc
  exact ⟨hc,fun k hk => by omega⟩

/-- The successive row counts for the eight-qubit example. -/
theorem eight_qubit_profile :
    (List.range 9).map (prefixCap 10 (format 8 2)) = [1,2,4,8,10,8,4,2,1] := by
  decide +kernel

end FlatteningBorderRank.LocalLower
end
end
