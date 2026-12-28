module

public import FlatteningBorderRank.Algebra.RealLimits
public import FlatteningBorderRank.Algebra.RealRotation

/-! # Support in a distinguished orthogonal frame

Assign distinct slots to the terms of an approximating sequence.
Orthogonal contraction kills all the terms before taking a limit.
The resulting coordinates depend only on unoriented lines, up to sign.
-/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Filter Topology

variable {d k : ℕ}

@[fun_prop] theorem frame_cont (a b : Fin 2) : Continuous (fun z => frame z a b) := by
  unfold frame
  split_ifs <;> fun_prop

theorem rot_sign {u t : Fin d → ℂ} (hu : ∀ i, u i ^ 2 = t i ^ 2) :
    ∃ r : ℝ, r^2 = 1 ∧ ∀ Y a, rot u Y a = r * rot t Y a := by
  have h (i) : ∃ r : ℝ, r^2 = 1 ∧ ∀ a b, frame (u i) a b = r * frame (t i) a b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu i) with hp | hn
    · exact ⟨1, by simp, by simp [hp]⟩
    refine ⟨-1, by norm_num, ?_⟩
    intro a b
    unfold frame
    split_ifs <;> simp [hn]
  choose s hs he using h
  refine ⟨∏ i, s i, by rw [← Finset.prod_pow]; simp [hs], ?_⟩
  intro Y a
  simp only [rot, he, Finset.prod_mul_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem trunc_sign {u t : Fin d → ℂ} (hu : ∀ i, u i ^ 2 = t i ^ 2)
    (ht : ∀ i, ‖t i‖ = 1) (c : ℂ) (k : ℕ) : trunc u c k = trunc t c k := by
  have hu' (i) : ‖u i‖ = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu i) with h|h <;> simp [h, ht]
  obtain ⟨r, _, hr⟩ := rot_sign hu
  apply rot_inj hu'
  funext a
  rw [rot_trunc hu', hr, rot_trunc ht]
  by_cases h : weight a < k <;> simp [h, hr]

/-- Choose one term at each slot, using every term in some slot of weight one. -/
theorem slot_assignment (hk : 0 < k) (a : FullIdx (format d)) (ha : k ≤ weight a) :
    ∃ j : Fin d → Fin k, ∀ t, ∃ i, a i = 1 ∧ j i = t := by
  let S := Finset.univ.filter (fun i => a i = 1)
  have hS : S.card = weight a := by
    rw [Finset.card_filter, weight]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize a i = b
    fin_cases b <;> rfl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := S) (by simpa [hS] using ha)
  let f : Fin k → Fin d := fun t => e t
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact ⟨Function.invFun f, fun t => ⟨f t, (Finset.mem_filter.mp (e t).property).2,
    Function.leftInverse_invFun hf t⟩⟩

theorem killed_coordinate {X : Arr ℝ (format d)} {f : Fin k → Fin d → Fin 2 → ℝ}
    (hf : ∀ a, X a = ∑ j, ∏ i, f j i (a i))
    (z : Fin k → Fin d → Circle) (hz : ∀ j i, ∑ b, perp (dir (z j i)) b * f j i b = 0)
    (a : FullIdx (format d)) (j : Fin d → Fin k) (hj : ∀ t, ∃ i, a i = 1 ∧ j i = t) :
    rot (fun i => z (j i) i) X a = 0 := by
  simp only [rot, hf, Finset.sum_mul, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [← Fintype.prod_sum (fun i b => f t i b * frame (z (j i) i) (a i) b)]
  obtain ⟨i, hi, hij⟩ := hj t
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi, hij]
  simpa [frame, perp, dir, mul_comm] using hz t i

theorem limit_support {Y : Arr ℝ (format d)} {X : ℕ → Arr ℝ (format d)}
    {f : ℕ → Fin k → Fin d → Fin 2 → ℝ} {z : ℕ → Fin k → Fin d → Circle}
    {u : Fin k → Fin d → Circle} (hk : 0 < k)
    (ht : Tendsto X atTop (𝓝 Y)) (hu : Tendsto z atTop (𝓝 u))
    (hf : ∀ n a, X n a = ∑ j, ∏ i, f n j i (a i))
    (hz : ∀ n j i, ∑ b, perp (dir (z n j i)) b * f n j i b = 0)
    (hs : ∀ i j, (u ⟨0,hk⟩ i : ℂ)^2 = (u j i : ℂ)^2)
    (a : FullIdx (format d)) (ha : k ≤ weight a) :
    rot (fun i => u ⟨0,hk⟩ i) Y a = 0 := by
  obtain ⟨j, hj⟩ := slot_assignment hk a ha
  let g (p : Arr ℝ (format d) × (Fin k → Fin d → Circle)) :=
    rot (fun i => p.2 (j i) i) p.1 a
  have hg : Continuous g := by
    unfold g rot
    refine continuous_finsetSum _ fun b _ => Continuous.mul ?_ ?_
    · exact (continuous_apply _).comp continuous_fst
    · refine continuous_finsetProd _ fun i _ => ?_
      exact (frame_cont _ _).comp (circle_coe_cont.comp
        ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd)))
  have lim := (hg.tendsto (Y,u)).comp (ht.prodMk_nhds hu)
  have hg0 : g (Y,u) = 0 :=
    tendsto_nhds_unique lim (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (killed_coordinate (hf n) (z n) (hz n) a j hj).symm))
  obtain ⟨r, _, hr⟩ := rot_sign (fun i => hs i (j i))
  rw [hr, show rot (fun i => u (j i) i) Y a = 0 from hg0, mul_zero]

theorem Nearest.support {c : ℂ} {Y : Arr ℝ (format d)} (h : Nearest c k Y)
    (hc : c ≠ 0) (hk : 0 < k) (hkd : k < d) :
    ∃ u : Fin d → Circle, ∀ a : FullIdx (format d), k ≤ weight a →
      rot (fun i => u i) Y a = 0 := by
  cases d with
  | zero => omega
  | succ d =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨X, f, z, u, ht, hu, hf, hz⟩ :=
        limiting_decomposition h.1 (border_exact (by omega) hc hkd hk h.2)
      refine ⟨u ⟨0,hk⟩, limit_support hk ht hu hf hz ?_⟩
      intro i j
      let p := Equiv.swap (0 : Fin (d+1)) i
      have hr := limit_kills (by omega) ht hu hf hz p
      have hline := (h.reorder p).unique hc (by omega) (hr ⟨0,hk⟩) (hr j)
      simpa only [p, Equiv.swap_apply_left] using hline

end FlatteningBorderRank.RealExample
end
end
