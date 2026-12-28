module

public import FlatteningBorderRank.Representation
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Simultaneous primary spaces and mixed products -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open Module MvPolynomial

variable {V σ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem sumProjections {ι : Type} [Fintype ι] (W : ι → Submodule ℂ V)
    (hind : iSupIndep W) (hsp : (⨆ i, W i) = ⊤) :
    (∑ i, finrank ℂ (W i)) = finrank ℂ V ∧
    ∃ P : ι → End ℂ V, ∑ i, P i = 1 ∧ ∀ i v, P i v ∈ W i := by
  classical
  let T : (∀ i, W i) →ₗ[ℂ] V := ∑ i, (W i).subtype ∘ₗ LinearMap.proj i
  have hT (x : ∀ i, W i) : T x = ∑ i, (x i : V) := by simp [T]
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hT] at hx
    exact funext fun i => Subtype.ext
      ( (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero W).mp hind Finset.univ
        (fun j => (x j : V)) (fun j _ => (x j).property) hx i (Finset.mem_univ i))
  have hsur : Function.Surjective T := by
    intro v
    have hv : v ∈ ⨆ i, W i := hsp.symm ▸ Submodule.mem_top
    obtain ⟨f, hf, hv⟩ := (Submodule.mem_iSup_iff_exists_finsupp W v).mp hv
    refine ⟨fun i => ⟨f i, hf i⟩, ?_⟩
    rw [hT, ← hv, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  let E := LinearEquiv.ofBijective T ⟨hinj, hsur⟩
  refine ⟨(finrank_pi_fintype ℂ).symm.trans E.finrank_eq,
    fun i => (W i).subtype ∘ₗ LinearMap.proj i ∘ₗ E.symm.toLinearMap, ?_, fun i v => (E.symm v i).2⟩
  ext v
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap, Submodule.subtype_apply, one_apply_eq_self] using
    (hT (E.symm v)).symm.trans (E.apply_symm_apply v)

private theorem imageDrops (N : End ℂ V) (W : Submodule ℂ V) (hw : W ≠ ⊥)
    (hinv : ∀ x ∈ W, N x ∈ W) (hn : ∀ x ∈ W, ∃ k : ℕ, (N ^ k) x = 0) :
    finrank ℂ (W.map N) < finrank ℂ W := by
  by_contra! h
  have hf := (N.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hf
  have hk : LinearMap.ker (N.domRestrict W) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hz (x : V) (hx : x ∈ W) (k : ℕ) (he : (N ^ k) x = 0) : x = 0 := by
    induction k with
    | zero => simpa using he
    | succ k ih =>
      have hmem : (N ^ k) x ∈ W := by
        clear ih he
        induction k with
        | zero => simpa
        | succ j hj => rw [pow_succ']; exact hinv _ hj
      rw [pow_succ'] at he
      exact ih (congrArg Subtype.val ((LinearMap.ker_eq_bot'.mp hk) ⟨_, hmem⟩ he))
  exact hw (eq_bot_iff.mpr fun x hx => by rw [Submodule.mem_bot]; exact (hn x hx).elim (hz x hx))

/-- Each factor strictly decreases the dimension of any nonzero invariant image.
Commutativity keeps the image invariant for the other factors. -/
theorem mixed_vanish (F : MvPolynomial σ ℂ →ₐ[ℂ] End ℂ V)
    (W : Submodule ℂ V) (hinv : ∀ i x, x ∈ W → F (X i) x ∈ W)
    (hn : ∀ i x, x ∈ W → ∃ k : ℕ, (F (X i) ^ k) x = 0)
    (α : σ →₀ ℕ) (hα : finrank ℂ W ≤ α.degree) (x : V) (hx : x ∈ W) :
    F (monomial α 1) x = 0 := by
  induction α using Finsupp.induction₂ generalizing W x with
  | zero =>
    rw [map_zero] at hα
    have hz : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hα)
    rw [hz, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  | add_single i b α _ hb ih =>
    clear hb
    induction b generalizing W x with
    | zero => simpa using ih W hinv hn (by simpa using hα) x hx
    | succ b ihb =>
      by_cases hw : W = ⊥
      · rw [hw, Submodule.mem_bot] at hx
        rw [hx, map_zero]
      let U := W.map (F (X i))
      have hu : U ≤ W := by
        rintro _ ⟨v, hv, rfl⟩
        exact hinv i _ hv
      have hi (j : σ) (z : V) (hz : z ∈ U) : F (X j) z ∈ U := by
        obtain ⟨v, hv, rfl⟩ := hz
        refine ⟨F (X j) v, hinv j v hv, ?_⟩
        exact DFunLike.congr_fun ((Commute.all (X i : MvPolynomial σ ℂ) (X j)).map F).eq v
      have hd := imageDrops (F (X i)) W hw (hinv i) (hn i)
      have hd' : finrank ℂ U ≤ (α + Finsupp.single i b).degree := by
        simp only [map_add, Finsupp.degree_single] at hα ⊢
        unfold U
        omega
      have hr := ihb U hi (fun j v hv => hn j v (hu hv)) hd' (F (X i) x) ⟨x, hx, rfl⟩
      rw [monomial_add_single, map_mul, map_pow, pow_succ, ← mul_assoc]
      rw [monomial_add_single, map_mul, map_pow] at hr
      exact hr

omit [FiniteDimensional ℂ V] in
theorem commutingEval (N : σ → End ℂ V) (hc : ∀ i j, Commute (N i) (N j)) :
    ∃ F : MvPolynomial σ ℂ →ₐ[ℂ] End ℂ V, ∀ i, F (X i) = N i := by
  let S := Algebra.adjoin ℂ (Set.range N)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact hc i j)
  let _ : CommRing S := { __ := (inferInstance : Ring S), mul_comm := IsMulCommutative.is_comm.comm }
  let n (i : σ) : S := ⟨N i, Algebra.subset_adjoin ⟨i,rfl⟩⟩
  refine ⟨S.val.comp (MvPolynomial.aeval n), fun i => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

/-- Simultaneous generalized eigenvalues, the corresponding projections and
evaluation at the nilpotent parts. Only the projected action must vanish. -/
structure SpectralData (B : σ → End ℂ V) where
  I : Type
  [finiteIndex : Fintype I]
  lam : I → σ → ℂ
  inj : Function.Injective lam
  full : ∀ χ, (⨅ j, (B j).maxGenEigenspace (χ j)) ≠ ⊥ → ∃ i, lam i = χ
  s : I → ℕ
  dim : ∀ i, s i = finrank ℂ (⨅ j, (B j).maxGenEigenspace (lam i j) : Submodule ℂ V)
  pos : ∀ i, 0 < s i
  total : ∑ i, s i = finrank ℂ V
  P : I → End ℂ V
  sumP : ∑ i, P i = 1
  F : I → MvPolynomial σ ℂ →ₐ[ℂ] End ℂ V
  shift : ∀ i j, F i (X j) = B j - lam i j • 1
  vanish : ∀ i (α : σ →₀ ℕ), s i ≤ α.degree → F i (monomial α 1) * P i = 0

attribute [instance] SpectralData.finiteIndex

/-- Joint generalized eigenspaces give the component sizes and projections.
The length bound on mixed products is local to the component. -/
theorem spectralData (B : σ → End ℂ V) (hc : ∀ i j, Commute (B i) (B j)) :
    Nonempty (SpectralData B) := by
  let W (χ : σ → ℂ) := ⨅ i, (B i).maxGenEigenspace (χ i)
  have hi : iSupIndep W :=
    End.independent_iInf_maxGenEigenspace_of_forall_mapsTo B
      (fun i j => End.mapsTo_maxGenEigenspace_of_comm (hc j i))
  have ht : (⨆ χ, W χ) = ⊤ :=
    End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      B (fun i j _ => hc i j) (fun i => End.iSup_maxGenEigenspace_eq_top (B i))
  let I := {χ // W χ ≠ ⊥}
  let _ : Fintype I := hi.fintypeNeBotOfFiniteDimensional
  have htop : (⨆ χ : I, W χ.val) = ⊤ := by
    apply top_unique
    rw [← ht]
    apply iSup_le
    intro χ
    by_cases hw : W χ = ⊥
    · rw [hw]; exact bot_le
    · exact le_iSup (fun χ : I => W χ.val) ⟨χ, hw⟩
  obtain ⟨hd,P,hP,hmem⟩ := sumProjections (fun χ : I => W χ.val)
    (hi.comp Subtype.coe_injective) htop
  have hN (χ : I) : ∃ F : MvPolynomial σ ℂ →ₐ[ℂ] End ℂ V,
      ∀ i, F (X i) = B i - χ.val i • 1 := by
    apply commutingEval
    intro i j
    exact ((hc i j).sub_right ((Commute.one_right _).smul_right _)).sub_left
      ((Commute.one_left _).smul_left _)
  choose F hF using hN
  refine ⟨⟨I, Subtype.val, Subtype.val_injective, fun χ hx => ⟨⟨χ, hx⟩, rfl⟩,
    fun χ => finrank ℂ (W χ.val), fun _ => rfl,
    fun χ => Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp χ.property),
    hd, P, hP, F, hF, ?_⟩⟩
  intro χ α hα
  ext v
  apply mixed_vanish (F χ) (W χ.val) _ _ α hα _ (hmem χ v)
  · intro i x hx
    rw [hF, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    apply (W χ.val).sub_mem _ ((W χ.val).smul_mem _ hx)
    refine (Submodule.mem_iInf _).mpr fun j => ?_
    exact End.mapsTo_maxGenEigenspace_of_comm (hc j i) (χ.val j)
      (((Submodule.mem_iInf _).mp hx) j)
  · intro i x hx
    rw [hF]
    exact (End.mem_maxGenEigenspace _ _ x).mp (((Submodule.mem_iInf _).mp hx) i)

end FlatteningBorderRank
end
end
