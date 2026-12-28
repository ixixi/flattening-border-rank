module

public import FlatteningBorderRank.PathRoot
public import FlatteningBorderRank.PathExact

/-! # Exact products over the reals, including sites with no real eigenvalue -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Finset

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)} {i : Fin d}
    {T : Choices m (Module.End ℝ V)}
local notation "E" => Module.End ℝ V

@[instance_reducible] def complexModule (J : E) (h : J^2 + 1 = 0) : Module ℂ V where
  smul z x := z.re • x + z.im • J x
  one_smul x := by change (1:ℂ).re • x + (1:ℂ).im • J x = x; simp
  zero_smul x := by change (0:ℂ).re • x + (0:ℂ).im • J x = 0; simp
  add_smul z w x := by
    change (z+w).re • x + (z+w).im • J x = z.re • x + z.im • J x + (w.re • x + w.im • J x)
    simp [add_smul]; abel
  smul_zero z := by change z.re • (0:V) + z.im • J 0 = 0; simp
  smul_add z x y := by
    change z.re • (x+y) + z.im • J (x+y) = z.re • x + z.im • J x + (z.re • y + z.im • J y)
    simp [smul_add]; abel
  mul_smul z w x := by
    change (z*w).re • x + (z*w).im • J x =
      z.re • (w.re • x + w.im • J x) + z.im • J (w.re • x + w.im • J x)
    have he : J (J x) = -x := DFunLike.congr_fun
      (show J * J = -1 from by rw [← pow_two]; exact eq_neg_of_add_eq_zero_left h) x
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, he, add_smul, sub_smul,
      smul_add, smul_smul, smul_neg]
    abel

section
variable [Module ℂ V] [IsScalarTower ℝ ℂ V]

theorem Pieces.realify {F : FullIdx m → Module.End ℂ V} {n : ℕ}
    (hf : Pieces (Via Complex.ofRealHom s) F n) :
    Pieces (Product s) (fun a => (F a).restrictScalars ℝ) (2*n) := by
  induction hf with
  | zero => simp only [mul_zero]; exact .zero
  | atom x y hp =>
    obtain ⟨c,rfl,rfl⟩ := hp
    let u := Complex.reCLM.toLinearMap.comp (y.restrictScalars ℝ)
    let v := Complex.imCLM.toLinearMap.comp (y.restrictScalars ℝ)
    have hm : Product s (fun a => ∏ i ∈ s, c i (a i)) 1 := ⟨c,rfl,rfl⟩
    refine ((Pieces.atom x u hm).add (Pieces.atom (Complex.I • x) v hm)).congr fun a => ?_
    ext w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      LinearMap.restrictScalars_apply, ← smul_add]
    rw [show u w • x + v w • Complex.I • x = y w • x from by
      rw [← IsScalarTower.algebraMap_smul ℂ (u w),← IsScalarTower.algebraMap_smul ℂ (v w),
        ← mul_smul,← add_smul]
      exact congrArg (fun z : ℂ => z • x) (Complex.re_add_im (y w))]
    exact (IsScalarTower.algebraMap_smul ℂ _ _).symm
  | add _ _ ha hb => rw [mul_add]; exact ha.add hb
  | mono _ hn ih => exact ih.mono (Nat.mul_le_mul_left _ hn)

omit [IsScalarTower ℝ ℂ V] in
theorem word_same (hc : Cross s T) {A : Choices m (Module.End ℂ V)} (ha : Cross s A)
    (he : ∀ j ∈ s, ∀ b x, A j b x = T j b x) (a : FullIdx m) (x : V) :
    word ha a x = word hc a x := by
  induction s using Finset.induction_on with
  | empty => unfold word; erw [noncommProd_empty,noncommProd_empty]; rfl
  | @insert j s hj ih =>
    have ht := subset_insert j s
    have h₁ : word hc a = T j (a j) * word (hc.mono ht) a := noncommProd_insert_of_notMem _ _ _ _ hj
    have h₂ : word ha a = A j (a j) * word (ha.mono ht) a := noncommProd_insert_of_notMem _ _ _ _ hj
    rw [h₁,h₂,mul_apply_eq_comp,mul_apply_eq_comp,he j (mem_insert_self _ _),
      ih (hc.mono ht) (ha.mono ht) (fun i hi => he i (ht hi))]
end

variable [FiniteDimensional ℝ V]

theorem real_from_complex (hc : Cross s T) (hi : i ∈ s) (J : E) (hj : Away s T i J)
    (he : J^2+1 = 0) :
    Pieces (Product s) (word hc) ((s.card+1) * paths (finrank ℝ V)) := by
  let : Module ℂ V := complexModule J he
  let : IsScalarTower ℝ ℂ V := ⟨fun r z x => by
    change (r • z).re • x + (r • z).im • J x = r • (z.re • x + z.im • J x)
    simp [smul_add, smul_smul]⟩
  let : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hq : 2 * finrank ℂ V = finrank ℝ V := by
    simpa only [Complex.finrank_real_complex] using finrank_mul_finrank ℝ ℂ V
  have hlin (j) (h : j ∈ s.erase i) (b : Fin (m j)) (z : ℂ) (x : V) :
      T j b (z • x) = z • T j b x := by
    obtain ⟨e,hj'⟩ := mem_erase.mp h
    change T j b (z.re • x + z.im • J x) = z.re • T j b x + z.im • J (T j b x)
    rw [map_add,map_smul,map_smul]
    exact congrArg (fun v => z.re • T j b x + z.im • v)
      (DFunLike.congr_fun (hj j hj' e.symm b).eq.symm x)
  let A : Choices m (Module.End ℂ V) := fun j b => if h : j ∈ s.erase i then
    { toFun := T j b, map_add' := map_add _, map_smul' := hlin j h b } else 0
  have hA (j) (h : j ∈ s.erase i) (b x) : A j b x = T j b x := by simp only [A, dite_eq_left h]; rfl
  have ha : Cross (s.erase i) A := by
    intro j hj k hk e b c
    apply LinearMap.ext
    intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hA j hj,hA k hk,hA j hj,hA k hk]
    exact DFunLike.congr_fun ((hc.mono (erase_subset i s)) j hj k hk e b c).eq x
  have h := (weighted_matrix ha).real_samples.realify
  have hr := h.shift_left product_append (notMem_erase i s) (T i) LinearMap.id LinearMap.id
  rw [insert_erase hi] at hr
  refine (hr.mono ?_).congr fun a => ?_
  · rw [← hq]
    calc
      _ = ((s.erase i).card+1) * (4 * finrank ℂ V * weighted (finrank ℂ V)) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.add_le_add_right (card_le_card (erase_subset i s)) _) (real_cost _)
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.restrictScalars_apply,
      word_same (hc.mono (erase_subset i s)) ha hA]
    exact DFunLike.congr_fun (word_step hc hi a).1.symm x

theorem real_matrix (hc : Cross s T) :
    Pieces (Product s) (word hc) ((s.card+1) * paths (finrank ℝ V)) := by
  refine matrix_induction product_append (paths_split.mul (s.card+1)) s.card ?_ le_rfl hc
  intro U _ _ _ _ S hs A ha hl
  suffices Pieces (Product S) (word ha) ((S.card+1) * paths (finrank ℝ U)) from
    this.mono (Nat.mul_le_mul_right _ (Nat.add_le_add_right hs _))
  by_cases he : ∀ i ∈ S, ∀ b, ∃ t : ℝ, ¬ IsUnit (A i b - t • 1)
  · exact ((local_triangular ha hl he (fun h => 2^h)).exact).mono (by rw [total_paths])
  push Not at he
  obtain ⟨i,hi,b,hb⟩ := he
  obtain ⟨J,hJ,h⟩ := complex_structure (hl i hi) (A := A i b)
    (fun j hj e c => ha i hi j hj e b c) hb
  exact real_from_complex ha hi J hJ h

end FlatteningBorderRank.Paths
