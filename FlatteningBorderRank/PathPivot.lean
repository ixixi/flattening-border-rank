module

public import FlatteningBorderRank.PathEnds
public import FlatteningBorderRank.CutDetails
public import FlatteningBorderRank.PathReal
public import FlatteningBorderRank.PathBounds

/-! # A pivot with both boundary functions retained -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank
open Paths Module SimApprox Finset

variable {K : Type} [NontriviallyNormedField K] {d l r : ℕ} {m : Fin d → ℕ}
    {X : Arr K m} (p : Pivot X r)

theorem Pivot.path_ends (hr : 0 < r) (hX : AllCuts r X) :
    ∃ (L : Coord m p.P → Dual K (Fin r → K)) (R : Coord m p.Q → (Fin r → K))
      (T : Choices m (End K (Fin r → K))) (hc : Cross p.G T),
      X = Paths.read L R (word hc) := by
  let fill {S : Finset (Fin d)} (x : Coord m S) : FullIdx m := fun i =>
    if hi : i ∈ S then x ⟨i,hi⟩ else p.u ⟨0,hr⟩ i
  let A := fun x : Coord m p.P => p.panel p.w (fun _ : Unit => fill x) p.v * p.base⁻¹
  let L : Coord m p.P → Dual K (Fin r → K) :=
    fun x => (LinearMap.proj ()).comp (Matrix.toLin' (A x))
  let R : Coord m p.Q → (Fin r → K) :=
    fun x j => p.panel p.w p.u (fun _ : Unit => fill x) j ()
  let T : Choices m (End K (Fin r → K)) := fun i b => Matrix.toLinAlgEquiv' (p.site i b)
  have hc : Cross p.G T := fun i hi j hj h b c =>
    (p.site_commute hX hr i hi j hj h b c).map Matrix.toLinAlgEquiv'
  refine ⟨L,R,T,hc,?_⟩
  funext a
  have hu : p.panel p.w (fun _ : Unit => fill (S := p.P) (fun i => a i.val)) p.v =
      p.panel p.w (fun _ : Unit => a) p.v := by
    ext i j
    simp only [Pivot.panel, Matrix.of_apply, slice]
    apply congrArg (evalAt X)
    funext k t
    by_cases h : k ∈ p.P <;> simp [mix,fill,pt,h]
  have hv : p.panel p.w p.u (fun _ : Unit => fill (S := p.Q) (fun i => a i.val)) =
      p.panel p.w p.u (fun _ : Unit => a) := by
    ext i j
    simp only [Pivot.panel, Matrix.of_apply, slice]
    apply congrArg (evalAt X)
    funext k t
    by_cases h : k ∈ p.Q <;> by_cases h' : k ∈ p.P <;> simp [mix,fill,pt,h,h']
  have hp : word hc a = Matrix.toLinAlgEquiv' (p.F (pt a)) := by
    have hg : p.F (pt a) = p.F (mix p.G (pt a) p.w) :=
      p.F_congr (fun i hi => by simp [mix,hi])
    rw [hg,p.F_product hX a (Subset.refl _) (fun j => p.site j (a j)) (fun _ _ => rfl)
      (fun j hj k hk h => p.site_commute hX hr j hj k hk h _ _)]
    exact (Finset.map_noncommProd p.G (fun j => p.site j (a j)) _ Matrix.toLinAlgEquiv').symm
  rw [Paths.read, hp, p.readout_eval hX]
  simp only [L,R,A,hu,hv,LinearMap.comp_apply,LinearMap.proj_apply]
  change p.readout a (p.F (pt a)) =
    (Matrix.mulVec _ (Matrix.mulVec (p.F (pt a)) _)) ()
  rw [Matrix.mulVec_mulVec]
  rfl

theorem path_reduction {𝕂 : Type} [RCLike 𝕂] {Y : Arr 𝕂 m}
    (hd : 0 < d) (h : AllCuts r Y) (hl : ∀ i, (flat {i} Y).rank ≤ l) :
    RankLE 1 Y ∨ ∃ (q : ℕ) (n : Fin d → ℕ) (P Q : Finset (Fin d))
      (L : Coord n P → Dual 𝕂 (Fin q → 𝕂)) (R : Coord n Q → (Fin q → 𝕂))
      (T : Choices n (End 𝕂 (Fin q → 𝕂))) (hc : Cross (P ∪ Q)ᶜ T)
      (A : (i : Fin d) → Matrix (Fin (m i)) (Fin (n i)) 𝕂),
      2 ≤ q ∧ q ≤ r ∧ P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧
      P.card+Q.card ≤ 2*(q-1) ∧ (∀ i, n i ≤ l) ∧
      mapAxes A (Paths.read L R (word hc)) = Y := by
  obtain ⟨S, _, hS⟩ := Finset.exists_max_image Finset.univ
    (fun S => (flat S Y).rank) Finset.univ_nonempty
  let q := (flat S Y).rank
  have hs : AllCuts q Y := fun S => hS S (Finset.mem_univ _)
  by_cases hsmall : q ≤ 1
  · exact .inl (rank_one_of_allCuts hd (fun Z => (hs Z).trans hsmall))
  obtain ⟨n,B,A,hn,hB,hA⟩ := compress_supports hs (fun i => le_min (hs {i}) (hl i))
  have ht := rank_flat_mapAxes A S B
  rw [hA] at ht
  obtain ⟨u⟩ := exists_pivot (by omega : 0 < q) ht
  obtain ⟨L,R,T,hc,he⟩ := u.path_ends (by omega) hB
  exact .inr ⟨q,n,u.P,u.Q,L,R,T,hc,A,by omega,h S,u.P_nonempty (by omega),
    u.Q_nonempty (by omega),u.disj,by have := u.hP; have := u.hQ; omega,
    fun i => (le_min_iff.mp (hn i)).2, (congrArg (mapAxes A) he.symm).trans hA⟩

end FlatteningBorderRank
