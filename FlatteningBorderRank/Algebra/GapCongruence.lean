module

public import FlatteningBorderRank.Algebra.GapProfile

/-! # Calculus for the error terms in the mixed moments -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open Asymptotics Finset Filter Topology

variable {ι α : Type*} {l : Filter ι} {s f g h p q : ι → ℝ} {a : ℝ}

/-- Convergent families agreeing up to an error of order s. -/
structure GapCongr (l : Filter ι) (s f g : ι → ℝ) : Prop where
  limit : ∃ a : ℝ, Tendsto f l (𝓝 a) ∧ Tendsto g l (𝓝 a)
  error : (fun n => f n - g n) =O[l] s

namespace GapCongr

theorem refl (hf : Tendsto f l (𝓝 a)) : GapCongr l s f f :=
  ⟨⟨a, hf, hf⟩, by simp only [sub_self]; exact isBigO_zero _ _⟩

theorem const (a : ℝ) : GapCongr l s (fun _ => a) (fun _ => a) :=
  refl tendsto_const_nhds

theorem small (hs : Tendsto s l (𝓝 0)) (C : ℝ) (hf : ∀ᶠ n in l, |f n| ≤ C * s n)
    (hpos : ∀ᶠ n in l, 0 ≤ s n) : GapCongr l s f (fun _ => 0) := by
  have hb : f =O[l] s := by
    apply IsBigO.of_bound C
    filter_upwards [hf, hpos] with n h₁ h₂
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h₂]
  exact ⟨⟨0, hb.trans_tendsto hs, tendsto_const_nhds⟩, by simpa using hb⟩

theorem bound (h : GapCongr l s f g) (hs : ∀ᶠ n in l, 0 ≤ s n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in l, |f n - g n| ≤ C * s n := by
  obtain ⟨C, hC, hc⟩ := h.error.exists_nonneg
  refine ⟨C, hC, ?_⟩
  filter_upwards [hs, hc.bound] with n hn he
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using he

theorem congr (h : GapCongr l s f g) (hf : f =ᶠ[l] p) (hg : g =ᶠ[l] q) :
    GapCongr l s p q := by
  obtain ⟨a, ha, hb⟩ := h.limit
  exact ⟨⟨a, ha.congr' hf, hb.congr' hg⟩, h.error.congr' (hf.sub hg) .rfl⟩

theorem symm (h : GapCongr l s f g) : GapCongr l s g f := by
  obtain ⟨a, ha, hb⟩ := h.limit
  refine ⟨⟨a, hb, ha⟩, ?_⟩
  simpa only [zero_sub, neg_sub] using (isBigO_zero (E' := ℝ) s l |>.sub h.error)

theorem trans [l.NeBot] (h₁ : GapCongr l s f g) (h₂ : GapCongr l s g h) :
    GapCongr l s f h := by
  obtain ⟨a, hf, hg⟩ := h₁.limit
  obtain ⟨b, hg', hh⟩ := h₂.limit
  obtain rfl := tendsto_nhds_unique hg hg'
  refine ⟨⟨a, hf, hh⟩, (h₁.error.add h₂.error).congr' ?_ .rfl⟩
  exact Eventually.of_forall fun n => by ring

theorem add (h₁ : GapCongr l s f g) (h₂ : GapCongr l s p q) :
    GapCongr l s (fun n => f n + p n) (fun n => g n + q n) := by
  obtain ⟨a, hf, hg⟩ := h₁.limit
  obtain ⟨b, hp, hq⟩ := h₂.limit
  refine ⟨⟨a+b, hf.add hp, hg.add hq⟩, (h₁.error.add h₂.error).congr' ?_ .rfl⟩
  exact Eventually.of_forall fun n => by ring

theorem sub (h₁ : GapCongr l s f g) (h₂ : GapCongr l s p q) :
    GapCongr l s (fun n => f n - p n) (fun n => g n - q n) := by
  obtain ⟨a, hf, hg⟩ := h₁.limit
  obtain ⟨b, hp, hq⟩ := h₂.limit
  refine ⟨⟨a-b, hf.sub hp, hg.sub hq⟩, (h₁.error.sub h₂.error).congr' ?_ .rfl⟩
  exact Eventually.of_forall fun n => by ring

theorem mul (h₁ : GapCongr l s f g) (h₂ : GapCongr l s p q) :
    GapCongr l s (fun n => f n * p n) (fun n => g n * q n) := by
  obtain ⟨a, hf, hg⟩ := h₁.limit
  obtain ⟨b, hp, hq⟩ := h₂.limit
  have he := (h₁.error.mul (hp.isBigO_one ℝ)).add (h₂.error.mul (hg.isBigO_one ℝ))
  refine ⟨⟨a*b, hf.mul hp, hg.mul hq⟩, he.congr' ?_ ?_⟩
  · exact Eventually.of_forall fun n => by ring
  · exact Eventually.of_forall fun n => mul_one _

theorem cancel (h : GapCongr l s (fun n => f n * p n) (fun n => g n * p n))
    (hp : Tendsto p l (𝓝 a)) (ha : a ≠ 0) : GapCongr l s f g := by
  have h' := h.mul (refl (hp.inv₀ ha))
  have he (u : ι → ℝ) : (fun n => u n * p n * (p n)⁻¹) =ᶠ[l] u := by
    filter_upwards [hp.eventually_ne ha] with n hn
    exact mul_inv_cancel_right₀ hn _
  exact h'.congr (he f) (he g)

theorem sum (S : Finset α) {F G : α → ι → ℝ} (h : ∀ i ∈ S, GapCongr l s (F i) (G i)) :
    GapCongr l s (fun n => ∑ i ∈ S, F i n) (fun n => ∑ i ∈ S, G i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (const (l := l) (s := s) 0)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod (S : Finset α) {F G : α → ι → ℝ} (h : ∀ i ∈ S, GapCongr l s (F i) (G i)) :
    GapCongr l s (fun n => ∏ i ∈ S, F i n) (fun n => ∏ i ∈ S, G i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (const (l := l) (s := s) 1)
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end GapCongr
end FlatteningBorderRank.RealExample
end
end
