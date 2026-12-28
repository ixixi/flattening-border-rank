module

public import FlatteningBorderRank.Algebra.CapAveraging
public import FlatteningBorderRank.Algebra.CapLayer

/-! # Repairing the coefficient bounds by a common dilation -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology

variable {d k : ℕ} {ι : Type*} {l : Filter ι} {r s t : ι → ℝ}
    {Y : ι → Fin k → ℝ} {y : Fin k → ℝ} {M : ι → ℕ → ℝ} {σ : ℝ}

/-- The quotient of the change by s has a continuous limit along
the family, even at indices where s vanishes. -/
structure CapChange (l : Filter ι) (s f g : ι → ℝ) (a q : ℝ) : Prop where
  left : Tendsto f l (𝓝 a)
  right : Tendsto g l (𝓝 a)
  rate : ∃ e : ι → ℝ, Tendsto e l (𝓝 q) ∧ ∀ n, f n - g n = s n * e n

namespace CapChange

variable {f g F G : ι → ℝ} {a b p q : ℝ}

theorem refl (h : Tendsto f l (𝓝 a)) : CapChange l s f f a 0 :=
  ⟨h,h,fun _ => 0,tendsto_const_nhds,by simp⟩

theorem add (h : CapChange l s f g a p) (h' : CapChange l s F G b q) :
    CapChange l s (fun n => f n + F n) (fun n => g n + G n) (a+b) (p+q) := by
  obtain ⟨e,he,ee⟩ := h.rate
  obtain ⟨u,hu,eu⟩ := h'.rate
  refine ⟨h.left.add h'.left,h.right.add h'.right,_,he.add hu,fun n => ?_⟩
  rw [mul_add, ← ee, ← eu]
  ring

theorem mul (h : CapChange l s f g a p) (h' : CapChange l s F G b q) :
    CapChange l s (fun n => f n * F n) (fun n => g n * G n) (a*b) (p*b+a*q) := by
  obtain ⟨e,he,ee⟩ := h.rate
  obtain ⟨u,hu,eu⟩ := h'.rate
  refine ⟨h.left.mul h'.left,h.right.mul h'.right,_,(he.mul h'.left).add (h.right.mul hu),
    fun n => ?_⟩
  rw [mul_add, ← mul_assoc, ← ee, mul_left_comm (s n), ← eu]
  ring

theorem pow (h : CapChange l s f g a p) (m : ℕ) :
    CapChange l s (fun n => f n ^ m) (fun n => g n ^ m) (a ^ m)
      (m * a ^ (m-1) * p) := by
  induction m with
  | zero => simpa using (refl (s := s) (l := l) (tendsto_const_nhds (x := (1 : ℝ))))
  | succ m ih =>
    have he : ↑m * a ^ (m-1) * p * a + a ^ m * p =
        (↑(m+1) : ℝ) * a ^ (m+1-1) * p := by
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
    simpa only [pow_succ, he] using ih.mul h

theorem finSum (S : Finset ℕ) {f g : ℕ → ι → ℝ} {a : ℕ → ℝ}
    (h : ∀ i ∈ S, CapChange l s (f i) (g i) (a i) 0) :
    CapChange l s (fun n => ∑ i ∈ S, f i n) (fun n => ∑ i ∈ S, g i n) (∑ i ∈ S, a i) 0 := by
  induction S using Finset.induction_on with
  | empty => simpa using (refl (s := s) (l := l) (tendsto_const_nhds (x := (0 : ℝ))))
  | @insert i S hi ih =>
    simpa only [sum_insert hi, add_zero] using
      (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem congr (h : CapChange l s f g a p) : GapCongr l s f g := by
  obtain ⟨e,he,ee⟩ := h.rate
  refine ⟨⟨_,h.left,h.right⟩, ((Asymptotics.isBigO_refl s l).mul (he.isBigO_one ℝ)).congr'
    ?_ ?_⟩
  · exact Eventually.of_forall fun n => (ee n).symm
  · exact Eventually.of_forall fun n => mul_one _

end CapChange

theorem capInjective (hY : Tendsto Y l (𝓝 y)) (hi : Function.Injective y) :
    ∀ᶠ n in l, Function.Injective (Y n) := by
  have h (i j : Fin k) : ∀ᶠ n in l, Y n i = Y n j → i = j := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    have ht := (hY.apply_nhds i).sub (hY.apply_nhds j)
    filter_upwards [ht.eventually_ne (sub_ne_zero.mpr (hi.ne he))] with n hn h
    exact (hn (sub_eq_zero.mpr h)).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => h i j] with n hn
  exact fun i j => hn i j

theorem capBasis_limit (hY : Tendsto Y l (𝓝 y)) (hi : Function.Injective y)
    (j : Fin k) (m : ℕ) :
    Tendsto (fun n => (Lagrange.basis univ (Y n) j).coeff m) l
      (𝓝 ((Lagrange.basis univ y j).coeff m)) :=
  (capBasis_coeff (Y := id) (z := y) (fun _ => by unfold id; fun_prop) hi j m).continuousAt.tendsto.comp hY

/-- The low moments determine the numerator of each repaired weight.
The top moment has no dependence on the dilation. All lower moments
tend to zero, so the change of this numerator is o(s). -/
theorem capDilationNumerator (hY : Tendsto Y l (𝓝 y)) (hi : Function.Injective y)
    (hm : ∀ m < k, Tendsto (fun n => M n m) l (𝓝 (if m = k-1 then σ else 0)))
    (hr : ∃ C, CapChange l s r (fun _ => 1) 1 C) (j : Fin k) :
    ∃ a, CapChange l s (fun n => scaledWeight (Y n) (M n) (r n) j)
      (fun n => scaledWeight (Y n) (M n) 1 j) a 0 := by
  obtain ⟨C,hr⟩ := hr
  let a m := (if m = k-1 then σ else 0) * (Lagrange.basis univ y j).coeff m * 1^(k-1-m)
  refine ⟨∑ m ∈ range k, a m, CapChange.finSum (range k) ?_⟩
  intro m h
  have hh := (CapChange.refl ((hm m (mem_range.mp h)).mul (capBasis_limit hY hi j m))).mul
    (hr.pow (k-1-m))
  by_cases he : m = k-1 <;> simpa [a, he] using hh

def capNumerator (d : ℕ) (t : ℝ) (Y : Fin k → ℝ) (M : ℕ → ℝ) (r : ℝ) (j : Fin k) : ℝ :=
  scaledWeight Y M r j ^ 2 * (1 + t^2 * (r * Y j)^2)^d

theorem capDilationChange (hY : Tendsto Y l (𝓝 y)) (hi : Function.Injective y)
    (ht : Tendsto t l (𝓝 0))
    (hm : ∀ m < k, Tendsto (fun n => M n m) l (𝓝 (if m = k-1 then σ else 0)))
    (hr : ∃ C, CapChange l s r (fun _ => 1) 1 C) (d : ℕ) (j : Fin k) :
    ∃ a, CapChange l s (fun n => capNumerator d (t n) (Y n) (M n) (r n) j)
      (fun n => capNumerator d (t n) (Y n) (M n) 1 j) a 0 := by
  obtain ⟨a,ha⟩ := capDilationNumerator hY hi hm hr j
  obtain ⟨C,hr⟩ := hr
  have hg := (CapChange.refl (ht.pow 2)).mul ((hr.mul (CapChange.refl (hY.apply_nhds j))).pow 2)
  have hh := (ha.pow 2).mul (((CapChange.refl (tendsto_const_nhds (x := 1))).add hg).pow d)
  exact ⟨a^2, by simpa [capNumerator] using hh⟩

theorem capDilation (hk : 2 ≤ k) (hY : Tendsto Y l (𝓝 y)) (hi : Function.Injective y)
    (ht : Tendsto t l (𝓝 0)) (hs : Tendsto s l (𝓝 0)) (hp : ∀ n, 0 ≤ s n)
    (hm : ∀ m < k, Tendsto (fun n => M n m) l (𝓝 (if m = k-1 then σ else 0)))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ n in l, ∀ j, capNumerator d (t n) (Y n) (M n) 1 j ≤ 1 + C * s n) :
    ∃ r : ι → ℝ, (∀ n, 1 ≤ r n) ∧ (∃ H, CapChange l s r (fun _ => 1) 1 H) ∧
      ∀ᶠ n in l, ∀ j, capNumerator d (t n) (Y n) (M n) (r n) j ≤ (r n ^ (k-1))^2 := by
  let r n := 1 + (C+1)*s n
  have hr (n) : 1 ≤ r n := le_add_of_nonneg_right (mul_nonneg (by positivity) (hp n))
  have hr' : ∃ H, CapChange l s r (fun _ => 1) 1 H := by
    refine ⟨C+1,?_,tendsto_const_nhds,fun _ => C+1,tendsto_const_nhds,fun n => ?_⟩
    · simpa [r] using ((hs.const_mul (C+1)).const_add 1)
    · unfold r
      ring
  refine ⟨r,hr,hr',eventually_all.mpr fun j => ?_⟩
  obtain ⟨_,hc⟩ := capDilationChange hY hi ht hm hr' d j
  obtain ⟨e,he,hh⟩ := hc.rate
  filter_upwards [hb, he.eventually_lt_const zero_lt_one] with n hn hen
  calc
    _ ≤ 1 + C*s n + s n := by
      linarith only [hn j, hh n, mul_le_mul_of_nonneg_left hen.le (hp n)]
    _ = r n ^ 1 := by unfold r; ring
    _ ≤ (r n ^ (k-1)) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (hr n) (by omega)

theorem capDilationMoments {Y : Fin k → ℝ} (hi : Function.Injective Y)
    (M : ℕ → ℝ) {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : m < k) :
    (∑ j, scaledWeight Y M r j / r^(k-1) * (r*Y j)^m) = M m := by
  calc
    _ = (∑ j, scaledWeight Y M r j * Y j ^ m) * r^m / r^(k-1) := by
      rw [sum_mul, sum_div]
      exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
    _ = _ := by
      rw [capMoments hi r hm, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega),
        mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]

end FlatteningBorderRank.RealExample
end
end
