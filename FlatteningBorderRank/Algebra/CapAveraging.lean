module

public import FlatteningBorderRank.Algebra.CapPenalty

/-! # Quadratic accuracy of averaging the slot coordinates -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {c : ℂ} {ι : Type*} {l : Filter ι} {A t : ι → ℝ}
  {w : ι → Fin k → ℝ} {v : ι → Fin k → Fin d → Circle}
  {u : ι → Fin d → Circle} {b : ι → Fin k → ℝ} {x : ι → Fin k → Fin d → ℝ}
  {U : Fin d → Circle} {β y : Fin k → ℝ}
variable {s : ι → ℝ}

theorem GapCongr.powers {f g : ι → ℝ} (h : GapCongr l s f g) (m : ℕ) :
    GapCongr l s (fun n => f n ^ m) (fun n => g n ^ m) := by
  simpa only [prod_const, card_range] using GapCongr.prod (range m) fun _ _ => h

theorem GapCongr.quadratic {f g p q : ι → ℝ}
    (h : GapCongr l s f g) (h' : GapCongr l s p q) :
    GapCongr l (fun n => s n ^ 2) (fun n => (f n - g n) * (p n - q n)) (fun _ => 0) := by
  obtain ⟨a,hf,hg⟩ := h.limit
  obtain ⟨b,hp,hq⟩ := h'.limit
  refine ⟨⟨0,?_,tendsto_const_nhds⟩,?_⟩
  · simpa using ((hf.sub hg).mul (hp.sub hq))
  · simpa only [sub_zero, sq, Pi.mul_def] using h.error.mul h'.error

/-- The linear term of a product about the diagonal. The estimate uses
only finite sums and products of convergent quantities. -/
theorem capProduct {f : ι → Fin d → ℝ} {g : ι → ℝ} {a : ℝ}
    (hg : Tendsto g l (𝓝 a)) (h : ∀ i, GapCongr l s (fun n => f n i) g)
    (S : Finset (Fin d)) :
    GapCongr l (fun n => s n ^ 2) (fun n => ∏ i ∈ S, f n i)
      (fun n => g n ^ S.card + g n ^ (S.card-1) * ∑ i ∈ S, (f n i - g n)) := by
  induction S using Finset.induction_on with
  | empty => simpa using GapCongr.const (l := l) (s := fun n => s n ^ 2) 1
  | @insert i S hi ih =>
    have hh : GapCongr l s (fun n => ∏ j ∈ S, f n j) (fun n => g n ^ S.card) := by
      simpa only [prod_const] using GapCongr.prod S fun j _ => h j
    obtain ⟨a',hi',hg'⟩ := (h i).limit
    have ht := (GapCongr.refl (s := fun n => s n^2) (hi'.sub hg')).mul (GapCongr.refl (hg.pow S.card))
    refine (((GapCongr.refl hg).mul ih).add ht |>.add ((h i).quadratic hh)).congr
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    · dsimp only
      rw [prod_insert hi]
      ring
    · dsimp only
      rw [card_insert_of_notMem hi, Nat.add_sub_cancel, sum_insert hi, pow_succ]
      by_cases hS : S = ∅
      · simp [hS]
      have hpow : g n * g n ^ (S.card-1) = g n ^ S.card := by
        rw [← pow_succ', Nat.sub_add_cancel (card_pos.mpr (ne_empty_iff_nonempty.mp hS))]
      linear_combination (∑ i ∈ S, (f n i - g n)) * hpow

/-- Each first variation has zero sum over a layer. -/
theorem capAverageMoment (hd : 0 < d) (hx : Tendsto x l (𝓝 (fun j _ => y j)))
    (hb : Tendsto b l (𝓝 β))
    (h : ∀ j i, GapCongr l s (fun n => x n j i) (fun n => capMean (x n) j))
    {m : ℕ} (hm : m ≤ d) :
    GapCongr l (fun n => s n ^ 2)
      (fun n => capAverage (mixedMoment (b n) (x n)) m)
      (fun n => ∑ j, b n j * capMean (x n) j ^ m) := by
  let L (n : ι) (j : Fin k) (S : Finset (Fin d)) :=
    capMean (x n) j ^ S.card + capMean (x n) j ^ (S.card-1) *
      ∑ i ∈ S, (x n j i - capMean (x n) j)
  have hh (S : Finset (Fin d)) (j : Fin k) := (GapCongr.refl (hb.apply_nhds j)).mul
    (capProduct (f := fun n => x n j) ((capMean_tendsto hd hx).apply_nhds j) (h j) S)
  have he (n : ι) (j : Fin k) :
      (∑ S ∈ capLayer d m, L n j S) = (capLayer d m).card * capMean (x n) j ^ m := by
    have he' (S) (hS : S ∈ capLayer d m) : L n j S =
        capMean (x n) j ^ m + capMean (x n) j ^ (m-1) *
          ∑ i ∈ S, (x n j i - capMean (x n) j) := by
      simp only [L, capLayer_mem.mp hS]
    rw [sum_congr rfl he', sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      capLayer_center (capMean_zero hd (x n) j), mul_zero, add_zero]
  refine ((GapCongr.sum (capLayer d m) fun S _ => GapCongr.sum univ
    (fun j _ => hh S j)).mul (GapCongr.const ((capLayer d m).card : ℝ)⁻¹)).congr
      (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm) (Eventually.of_forall fun n => ?_)
  change (∑ S ∈ capLayer d m, ∑ j, b n j * L n j S) * _ = _
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, he]
  have hn := (capLayer_pos hm).ne'
  field_simp

/-- The same cancellation applies to the squared normalization factors. -/
theorem capAverageLength [l.NeBot] (hd : 0 < d) (ht : Tendsto t l (𝓝 0))
    (hx : Tendsto x l (𝓝 (fun j _ => y j)))
    (h : ∀ j i, GapCongr l s (fun n => x n j i) (fun n => capMean (x n) j)) (j : Fin k) :
    GapCongr l (fun n => s n ^ 2)
      (fun n => ∏ i, (1 + (t n*x n j i)^2))
      (fun n => (1 + (t n*capMean (x n) j)^2)^d) := by
  let g (n : ι) := 1 + (t n * capMean (x n) j)^2
  let f (n : ι) (i : Fin d) := 1 + (t n * x n j i)^2
  have hg : Tendsto g l (𝓝 1) := by
    simpa using! ((ht.mul ((capMean_tendsto hd hx).apply_nhds j)).pow 2).const_add 1
  have hf (i : Fin d) : GapCongr l s (fun n => f n i) g :=
    (GapCongr.const 1).add (((GapCongr.refl ht).mul (h j i)).powers 2)
  have hh : GapCongr l (fun n => s n ^ 2) (fun n => ∑ i, (f n i - g n)) (fun _ => 0) := by
    refine ((GapCongr.refl (ht.pow 2)).mul (GapCongr.sum univ
      fun i _ => (h j i).quadratic (h j i))).congr
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => by simp)
    dsimp only
    have hz := capMean_zero hd (x n) j
    rw [← add_zero (t n^2 * _), ← mul_zero (2 * t n^2 * capMean (x n) j), ← hz,
      mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold f g; ring
  refine (capProduct hg hf univ).trans ?_
  simp only [card_univ, Fintype.card_fin]
  simpa only [mul_zero, add_zero, g] using
    (GapCongr.refl (hg.pow d)).add ((GapCongr.refl (hg.pow (d-1))).mul hh)

end FlatteningBorderRank.RealExample
end
end
