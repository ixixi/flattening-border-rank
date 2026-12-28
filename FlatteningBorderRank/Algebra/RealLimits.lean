module

public import FlatteningBorderRank.Algebra.RealLines
public import FlatteningBorderRank.Algebra.RealTail

/-! # Limiting directions and degeneration of real decompositions -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology

variable {d k : ℕ}

@[fun_prop] theorem circle_coe_cont : Continuous (fun z : Circle => (z : ℂ)) :=
  continuous_subtypeVal

@[fun_prop] theorem dir_cont (i : Fin 2) : Continuous (fun z => dir z i) := by
  by_cases h : i = 0 <;> simp only [dir, h, ↓reduceIte] <;> fun_prop

@[fun_prop] theorem perp_dir_cont (i : Fin 2) : Continuous (fun z => perp (dir z) i) := by
  by_cases h : i = 0 <;> simp only [perp, h, ↓reduceIte] <;> fun_prop

/-- The squared-error level of the minimum. -/
def Nearest (c : ℂ) (k : ℕ) (Y : Arr ℝ (format d)) : Prop :=
  BorderRankLE k Y ∧ sqF (T d c - Y) = Complex.normSq c * binTail d k

theorem Nearest.reorder {c : ℂ} {Y : Arr ℝ (format d)} (h : Nearest c k Y)
    (p : Equiv.Perm (Fin d)) : Nearest c k (reorder p Y) := by
  refine ⟨reorder_border p h.1, ?_⟩
  have h' := reorder_sqF p (T d c - Y)
  rw [reorder_sub, reorder_T] at h'
  exact h'.trans h.2

theorem border_of_limit {Y : Arr ℝ (format d)} {X : ℕ → Arr ℝ (format d)}
    (hr : ∀ n, RankLE k (X n)) (ht : Tendsto X atTop (𝓝 Y)) : BorderRankLE k Y := by
  intro η hη
  have h : Continuous (fun Z => sqF (Y - Z)) := by
    simp only [sqF, Pi.sub_apply]
    fun_prop
  obtain ⟨n, hn⟩ := ((h.tendsto Y).comp ht).eventually_lt_const
    (show sqF (Y - Y) < η by simpa [sqF] using hη) |>.exists
  exact ⟨_, hr n, hn⟩

theorem border_contract (hd : 0 < d) (w : Fin 2 → ℝ) {Y : Arr ℝ (format (d+1))}
    (hr : BorderRankLE k Y) : BorderRankLE k (contract w Y) := by
  intro η hη
  let m := Complex.normSq (scalar w)
  have hm : 0 ≤ m := Complex.normSq_nonneg _
  obtain ⟨X, hr', he⟩ := hr (η/(m+1)) (by positivity)
  refine ⟨_, rank_contract hd w hr', ?_⟩
  rw [← contract_sub]
  refine (contract_bound w _).trans_lt ?_
  have hn := sqF_nonneg (Y - X)
  rw [lt_div_iff₀ (by positivity)] at he
  change m * sqF _ < η
  linarith

/-- In each slot, an annihilating contraction identifies the unique
minimizing line of the residual. -/
theorem Nearest.line {c : ℂ} {Y : Arr ℝ (format (d+1))} {u : Circle}
    (h : Nearest c (k+1) Y) (hc : c ≠ 0) (hk : k < d)
    (hr : BorderRankLE k (contract (perp (dir u)) Y)) :
    let q := excess (T (d+1) c - Y) (Complex.normSq c * binTail d (k+1))
    (∀ x, 0 ≤ q x) ∧ q (dir u) = 0 ∧
      q (perp (dir u)) = Complex.normSq c * ↑((d-1).choose k) ∧ 0 < q (perp (dir u)) := by
  let q := excess (T (d+1) c - Y) (Complex.normSq c * binTail d (k+1))
  have hd : 0 < d := by omega
  have hl (x) : 0 ≤ q x := by
    have hb := border_lower hd (scalar x * c) (border_contract hd x h.1)
    rw [Complex.normSq_mul, mul_assoc, ← contract_T, ← contract_sub] at hb
    exact sub_nonneg.mpr hb
  have hp := border_lower hd (scalar (perp (dir u)) * c) hr
  rw [Complex.normSq_mul, dir_perp_norm, one_mul, ← contract_T, ← contract_sub] at hp
  have ha := contraction_identity (dir u) (T (d+1) c - Y)
  rw [dir_perp_norm, one_mul, h.2, binTail_step hd] at ha
  have hu := hl (dir u)
  refine ⟨hl, ?_, ?_, ?_⟩
  · unfold q at hu
    unfold excess at hu ⊢
    rw [dir_scalar, Circle.normSq_coe] at hu ⊢
    linarith only [hu, hp, ha]
  · unfold q at hu
    unfold excess at hu ⊢
    rw [dir_scalar, Circle.normSq_coe] at hu
    rw [dir_perp_norm]
    rw [binTail_diff hk] at hp ha
    linarith only [hu, hp, ha]
  · unfold excess
    rw [dir_perp_norm]
    have hs := mul_lt_mul_of_pos_left (binTail_strict hk) (Complex.normSq_pos.mpr hc)
    linarith only [hp, hs]

theorem Nearest.unique {c : ℂ} {Y : Arr ℝ (format (d+1))} {u v : Circle}
    (h : Nearest c (k+1) Y) (hc : c ≠ 0) (hk : k < d)
    (hu : BorderRankLE k (contract (perp (dir u)) Y))
    (hv : BorderRankLE k (contract (perp (dir v)) Y)) :
    (u : ℂ)^2 = (v : ℂ)^2 := by
  obtain ⟨hl, h0, _, hpos⟩ := h.line hc hk hu
  exact unique_line hl h0 hpos (h.line hc hk hv).2.1

/-- Exact border rank allows a convergent sequence with exactly k slots. -/
theorem exact_sequence {Y : Arr ℝ (format d)} (h : BorderRankLE k Y)
    (hex : ¬ BorderRankLE (k-1) Y) :
    ∃ (X : ℕ → Arr ℝ (format d)) (f : ℕ → Fin k → Fin d → Fin 2 → ℝ),
      Tendsto X atTop (𝓝 Y) ∧ ∀ n a, X n a = ∑ j, ∏ i, f n j i (a i) := by
  unfold BorderRankLE at hex
  push Not at hex
  obtain ⟨η, hη, hnot⟩ := hex
  let S : Set (Arr ℝ (format d)) :=
    {Z | ∃ f : Fin k → Fin d → Fin 2 → ℝ, ∀ a, Z a = ∑ j, ∏ i, f j i (a i)}
  have hy : Y ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨X, ⟨s, hs, f, hf⟩, he⟩ := h (min η (δ^2)) (lt_min hη (by positivity))
    have hsk : s = k := by
      by_contra hne
      exact (lt_min_iff.mp he).1.not_ge (hnot X ⟨s, by omega, f, hf⟩)
    subst s
    refine ⟨X, ⟨f, hf⟩, ?_⟩
    rw [dist_pi_lt_iff hδ]
    intro a
    rw [dist_eq_norm]
    have hl : ‖Y a - X a‖^2 ≤ sqF (Y - X) :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖(Y-X) i‖) (Finset.mem_univ a)
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hl.trans_lt (lt_min_iff.mp he).2)
  obtain ⟨X, hx, ht⟩ := mem_closure_iff_seq_limit.mp hy
  change ∀ n, ∃ f : Fin k → Fin d → Fin 2 → ℝ, ∀ a, X n a = ∑ j, ∏ i, f j i (a i) at hx
  choose f hf using hx
  exact ⟨X, f, ht, hf⟩

/-- Only unit directions enter the compactness argument. -/
theorem limiting_decomposition {Y : Arr ℝ (format d)} (h : BorderRankLE k Y)
    (hex : ¬ BorderRankLE (k-1) Y) :
    ∃ (X : ℕ → Arr ℝ (format d)) (f : ℕ → Fin k → Fin d → Fin 2 → ℝ)
      (z : ℕ → Fin k → Fin d → Circle) (u : Fin k → Fin d → Circle),
      Tendsto X atTop (𝓝 Y) ∧ Tendsto z atTop (𝓝 u) ∧
      (∀ n a, X n a = ∑ j, ∏ i, f n j i (a i)) ∧
      ∀ n j i, ∑ b, perp (dir (z n j i)) b * f n j i b = 0 := by
  obtain ⟨X, f, ht, hf⟩ := exact_sequence h hex
  choose z hz using fun n j i => unit_direction (f n j i)
  obtain ⟨u, φ, hφ, hu⟩ := CompactSpace.tendsto_subseq z
  exact ⟨X ∘ φ, f ∘ φ, z ∘ φ, u, ht.comp hφ.tendsto_atTop, hu,
    fun n => hf (φ n), fun n => hz (φ n)⟩

theorem limit_kills (hd : 0 < d) {Y : Arr ℝ (format (d+1))}
    {X : ℕ → Arr ℝ (format (d+1))} {f : ℕ → Fin (k+1) → Fin (d+1) → Fin 2 → ℝ}
    {z : ℕ → Fin (k+1) → Fin (d+1) → Circle} {u : Fin (k+1) → Fin (d+1) → Circle}
    (ht : Tendsto X atTop (𝓝 Y)) (hu : Tendsto z atTop (𝓝 u))
    (hf : ∀ n a, X n a = ∑ j, ∏ i, f n j i (a i))
    (hz : ∀ n j i, ∑ b, perp (dir (z n j i)) b * f n j i b = 0)
    (p : Equiv.Perm (Fin (d+1))) (j : Fin (k+1)) :
    BorderRankLE k (contract (perp (dir (u j (p 0)))) (reorder p Y)) := by
  let g (t : Arr ℝ (format (d+1)) × (Fin (k+1) → Fin (d+1) → Circle)) :=
    contract (perp (dir (t.2 j (p 0)))) (reorder p t.1)
  have hg : Continuous g := by
    unfold g contract reorder
    refine continuous_pi fun a => ?_
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
    · exact (perp_dir_cont i).comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd))
    · exact (continuous_apply _).comp continuous_fst
  apply border_of_limit _ ((hg.tendsto (Y,u)).comp (ht.prodMk_nhds hu))
  intro n
  exact rank_contract_head hd (fun j i => f n j (p i)) (reorder_decomp p (hf n)) j _
    (hz n j (p 0))

/-- A sum with coefficients separated from unit factors. -/
def weightedSum (w : Fin k → ℝ) (u : Fin k → Fin d → Circle) : Arr ℝ (format d) :=
  fun a => ∑ j, w j * ∏ i, dir (u j i) (a i)

/-- A uniform error gap for any fixed cap on the normalized coefficients. -/
theorem bounded_weight_gap (hk : 2 ≤ k) (hkd : k < d) {c : ℂ} (hc : c ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Fin k → ℝ) (u : Fin k → Fin d → Circle),
      (∀ j, |w j| ≤ B) →
      Complex.normSq c * binTail d k + δ ≤ sqF (T d c - weightedSum w u) := by
  let W := { w : Fin k → ℝ | ∀ j, w j ∈ Set.Icc (-B) B }
  let S := W ×ˢ (Set.univ : Set (Fin k → Fin d → Circle))
  have hW : IsCompact W := isCompact_pi_infinite fun _ => isCompact_Icc
  have hS : IsCompact S := hW.prod isCompact_univ
  have hn : S.Nonempty :=
    ⟨(0,1), (fun _ => ⟨neg_nonpos.mpr hB, hB⟩), Set.mem_univ _⟩
  let g (x : (Fin k → ℝ) × (Fin k → Fin d → Circle)) :=
    sqF (T d c - weightedSum x.1 x.2)
  have hg : Continuous g := by
    simp only [g, sqF, Pi.sub_apply, weightedSum]
    refine continuous_finsetSum _ fun a _ => ?_
    apply Continuous.pow
    apply Continuous.norm
    refine Continuous.sub continuous_const ?_
    refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_
    · exact (continuous_apply _).comp continuous_fst
    · refine continuous_finsetProd _ fun i _ => ?_
      exact (dir_cont _).comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd))
  obtain ⟨x, _, hmin⟩ := hS.exists_isMinOn hn hg.continuousOn
  have hr : RankLE k (weightedSum x.1 x.2) := by
    simpa only [Fintype.card_fin] using rank_of_weighted (X := weightedSum x.1 x.2)
      (by omega) x.1 (fun j i => dir (x.2 j i)) (fun _ => rfl)
  refine ⟨g x - Complex.normSq c * binTail d k, sub_pos.mpr (strict_lower hk hkd hc hr), ?_⟩
  intro w u hw
  rw [add_comm, sub_add_cancel]
  exact hmin (a := (w,u)) (show (w,u) ∈ S from ⟨fun j => abs_le.mp (hw j), Set.mem_univ _⟩)

/-- Along any minimizing sequence the maximum absolute coefficient tends to infinity.
This holds regardless of the behavior of the tensors themselves. -/
theorem weights_escape (hk : 2 ≤ k) (hkd : k < d) {c : ℂ} (hc : c ≠ 0)
    (w : ℕ → Fin k → ℝ) (u : ℕ → Fin k → Fin d → Circle)
    (ht : Tendsto (fun n => sqF (T d c - weightedSum (w n) (u n))) atTop
      (𝓝 (Complex.normSq c * binTail d k))) (B : ℝ) :
    ∀ᶠ n in atTop, ∃ j, B < |w n j| := by
  obtain ⟨δ, hδ, hgap⟩ := bounded_weight_gap hk hkd hc |B| (abs_nonneg _)
  filter_upwards [ht.eventually_lt_const (lt_add_of_pos_right _ hδ)] with n hn
  by_contra! h
  exact hn.not_ge (hgap _ _ (fun j => (h j).trans (le_abs_self _)))

end FlatteningBorderRank.RealExample
end
end
