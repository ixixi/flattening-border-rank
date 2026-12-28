module

public import FlatteningBorderRank.Algebra.CapDilation

/-! # A symmetric comparison with exact low-layer means -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {ι : Type*} {l : Filter ι} {A t : ι → ℝ}
  {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}
  {u : ι → Fin d → Circle} {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ}
  {U : Fin d → Circle} {β y : Fin k → ℝ}
variable {s : ι → ℝ} {Y : ι → Fin k → ℝ} {M : ι → ℕ → ℝ} {σ : ℝ}

theorem capInterpolant (hY : Tendsto Y l (𝓝 y)) (hi : Function.Injective y)
    (hm : ∀ m < k, GapCongr l s (fun n => M n m) (fun n => ∑ j, b n j * Y n j ^ m))
    (j : Fin k) :
    GapCongr l s (fun n => scaledWeight (Y n) (M n) 1 j) (fun n => b n j) := by
  have hh := GapCongr.sum (range k) fun m h =>
    (hm m (mem_range.mp h)).mul (GapCongr.refl (capBasis_limit hY hi j m))
  refine hh.congr (Eventually.of_forall fun _ => by simp [scaledWeight]) ?_
  filter_upwards [capInjective hY hi] with n hn
  have he := capWeight_unique (b := b n) (f := fun m => ∑ j, b n j * Y n j ^ m)
    (t := 1) hn (fun m _ => by simp)
  simpa only [scaledWeight, one_pow, mul_one] using (congrFun he j).symm

/-- A common allowance for the excess of all the squared weights after
the undilated Vandermonde solve. -/
theorem capAllowance [l.NeBot] (hd : 0 < d) (ht : Tendsto t l (𝓝 0))
    (hx : Tendsto x l (𝓝 (fun j _ => y j))) (hi : Function.Injective y)
    (h : ∀ j i, GapCongr l s (fun n => x n j i) (fun n => capMean (x n) j))
    (ha : ∀ᶠ n in l, ∀ j, b n j ^ 2 * (∏ i, (1 + (t n*x n j i)^2)) ≤ 1)
    (hm : ∀ m < k, GapCongr l (fun n => s n ^ 2) (fun n => M n m)
      (fun n => ∑ j, b n j * capMean (x n) j ^ m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in l, ∀ j,
      capNumerator d (t n) (capMean (x n)) (M n) 1 j ≤ 1 + C*s n ^ 2 := by
  have hh (j : Fin k) : GapCongr l (fun n => s n ^ 2)
      (fun n => capNumerator d (t n) (capMean (x n)) (M n) 1 j)
      (fun n => b n j ^ 2 * ∏ i, (1 + (t n*x n j i)^2)) := by
    simpa only [capNumerator, one_mul, mul_pow] using
      ((capInterpolant (capMean_tendsto hd hx) hi hm j).powers 2).mul
        (capAverageLength hd ht hx h j).symm
  choose C hC hh' using fun j => (hh j).bound (Eventually.of_forall fun _ => sq_nonneg _)
  refine ⟨∑ j, C j, sum_nonneg fun j _ => hC j, ?_⟩
  filter_upwards [ha, eventually_all.mpr hh'] with n hn hnj j
  have hle := mul_le_mul_of_nonneg_right (single_le_sum (f := C)
    (fun i _ => hC i) (mem_univ j)) (sq_nonneg (s n))
  linarith only [hn j, (abs_le.mp (hnj j)).2, hle]

/-- The repaired tuple matches the averaged scaled moments below k,
and it matches them through O(s²) in every layer. -/
theorem capRepair [l.NeBot] (hk : 2 ≤ k) (hkd : k < d)
    (ht : Tendsto t l (𝓝 0)) (hs : Tendsto s l (𝓝 0))
    (hx : Tendsto x l (𝓝 (fun j _ => y j))) (hi : Function.Injective y)
    (h : ∀ j i, GapCongr l s (fun n => x n j i) (fun n => capMean (x n) j))
    (hb : Tendsto b l (𝓝 β))
    (ha : ∀ᶠ n in l, ∀ j, b n j ^ 2 * (∏ i, (1 + (t n*x n j i)^2)) ≤ 1)
    (hl : Matches β (fun j (_ : Fin d) => y j) σ) :
    ∃ B Z : ι → Fin k → ℝ,
      (∀ᶠ n in l, ∀ j, B n j ^ 2 * (1 + t n ^ 2 * Z n j ^ 2)^d ≤ 1) ∧
      (∀ m < k, ∀ᶠ n in l, (∑ j, B n j * Z n j ^ m) =
        capAverage (mixedMoment (b n) (x n)) m) ∧
      ∀ m ≤ d, GapCongr l (fun n => s n ^ 2) (fun n => ∑ j, B n j * Z n j ^ m)
        (fun n => capAverage (mixedMoment (b n) (x n)) m) := by
  let Y n := capMean (x n)
  let M n := capAverage (mixedMoment (b n) (x n))
  have hd : 0 < d := by omega
  have hY := capMean_tendsto hd hx
  have hm (m) (hm : m ≤ d) : GapCongr l (fun n => s n ^ 2) (fun n => M n m)
      (fun n => ∑ j, b n j * Y n j ^ m) := capAverageMoment hd hx hb h hm
  have hm' (m) (hm : m < k) : Tendsto (fun n => M n m) l
      (𝓝 (if m = k-1 then σ else 0)) := by
    refine capAverage_tendsto (F := fun n => mixedMoment (b n) (x n)) (by omega) ?_
    intro S hS
    rw [← hS, ← hl S (by omega)]
    exact ((mixedMoment_cont S).tendsto _).comp (hb.prodMk_nhds hx)
  have hm₀ := fun m (_ : m < k) => hm m (by omega)
  obtain ⟨C,hC,hb'⟩ := capAllowance hd ht hx hi h ha hm₀
  have hs' : Tendsto (fun n => s n ^ 2) l (𝓝 0) := by simpa using hs.pow 2
  obtain ⟨r,hr,hr',hc⟩ := capDilation hk hY hi ht hs' (fun n => sq_nonneg _) hm' hC hb'
  let B n j := scaledWeight (Y n) (M n) (r n) j / r n ^ (k-1)
  let Z n j := r n * Y n j
  have hrp n := zero_lt_one.trans_le (hr n)
  refine ⟨B,Z,?_,?_,?_⟩
  · filter_upwards [hc] with n hn j
    unfold B Z
    rw [div_pow, div_mul_eq_mul_div, div_le_one (sq_pos_of_ne_zero (pow_ne_zero _ (hrp n).ne'))]
    exact hn j
  · intro m hm
    filter_upwards [capInjective hY hi] with n hn
    exact capDilationMoments hn (M n) (hrp n) hm
  · intro m hmd
    have hr₁ : GapCongr l (fun n => s n ^ 2) r (fun _ => 1) := hr'.choose_spec.congr
    have hz (j) : GapCongr l (fun n => s n ^ 2) (fun n => Z n j) (fun n => Y n j) := by
      simpa only [one_mul] using hr₁.mul (GapCongr.refl (hY.apply_nhds j))
    have hB (j) : GapCongr l (fun n => s n ^ 2) (fun n => B n j) (fun n => b n j) := by
      obtain ⟨_,hn⟩ := capDilationNumerator hY hi hm' hr' j
      have hw := hn.congr.trans (capInterpolant hY hi hm₀ j)
      have ht' := ((GapCongr.refl (hb.apply_nhds j)).mul (hr₁.powers (k-1))).symm
      refine GapCongr.cancel (p := fun n => r n^(k-1)) ?_
        (hr'.choose_spec.left.pow (k-1)) (by simp)
      apply hw.congr (q := fun n => b n j) (p := fun n => B n j * r n^(k-1)) ?_ .rfl |>.trans
      · simpa only [one_pow, mul_one] using ht'
      · exact Eventually.of_forall fun n => (div_mul_cancel₀ _ (pow_ne_zero _ (hrp n).ne')).symm
    exact (GapCongr.sum univ fun j _ => (hB j).mul ((hz j).powers m)).trans (hm m hmd).symm

end FlatteningBorderRank.RealExample
end
end
