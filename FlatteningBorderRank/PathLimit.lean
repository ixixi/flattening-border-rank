module

public import FlatteningBorderRank.PathMatrix

/-! # Limits over the Boolean directions, retaining the zero direction -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.Paths
open Module SimApprox Finset Polynomial Filter Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d)}
    {F : FullIdx m → Module.End ℂ V} {n : ℕ}

theorem rays_limit (s : Finset (Fin d)) (c : Fin d → ℂ) (b : Fin d → ℕ → ℂ) (h : ℕ) :
    Tendsto (fun z : ℂ => (z^h)⁻¹ * (rays s c b h).eval z) (𝓝[≠] (0 : ℂ))
      (𝓝 ((rays s c b h).coeff h)) := by
  have hd : X^h ∣ rays s c b h := X_pow_dvd_iff.mpr fun k hk => by
    rw [rays_coeff _ _ _ hk.le, ite_eq_right hk.ne]
  obtain ⟨p,hp⟩ := hd
  rw [hp, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
  apply (tendsto_nhdsWithin_of_tendsto_nhds (p.continuous.tendsto 0)).congr'
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  have hne : z ≠ 0 := hz
  simp [eval_mul, eval_pow, inv_mul_cancel_left₀ (pow_ne_zero h hne)]

theorem rays_pieces (s : Finset (Fin d)) (c : Choices m ℂ) (b : Choices m (ℕ → ℂ))
    (h : ℕ) (x : V) (y : Dual ℂ V) (z : ℂ) :
    Pieces (Product s) (fun a => ((z^h)⁻¹ *
      (rays s (fun i => c i (a i)) (fun i => b i (a i)) h).eval z) • y.smulRight x) (2^h) := by
  let g (B : Finset ℕ) : Choices m ℂ := fun i v => (∑ j ∈ B, b i v j) * z + c i v
  let u (B : Finset ℕ) := (z^h)⁻¹ * (sign (range h) B : ℂ)
  have hs := Pieces.sum_const (range h).powerset
    (fun B a => (∏ i ∈ s, g B i (a i)) • y.smulRight (u B • x))
    (fun B _ => Pieces.atom (u B • x) y
      (show Product s (fun a => ∏ i ∈ s, g B i (a i)) 1 from ⟨g B,rfl,rfl⟩))
  rw [card_powerset,card_range,mul_one] at hs
  refine hs.congr fun a => ?_
  simp only [rays,diff,eval_finsetSum,eval_smul,affine,eval_prod,eval_mul,eval_C,eval_X,eval_add,
    Finset.mul_sum,Finset.sum_smul]
  refine sum_congr rfl fun B _ => ?_
  ext v
  simp [u,g,smul_smul,mul_assoc,mul_left_comm,mul_comm]

theorem Pieces.limit (hf : Pieces (Packet (fun h => 2^h) s) F n) :
    ∃ G : ℂ → FullIdx m → Module.End ℂ V, (∀ z, Pieces (Product s) (G z) n) ∧
      ∀ (a : FullIdx m) (x : V) (y : Dual ℂ V),
        Tendsto (fun z => y (G z a x)) (𝓝[≠] (0 : ℂ)) (𝓝 (y (F a x))) := by
  induction hf with
  | zero => exact ⟨fun _ _ => 0,fun _ => .zero,fun _ _ _ => tendsto_const_nhds⟩
  | atom x y hp =>
    obtain ⟨c,b,h,rfl,rfl⟩ := hp
    refine ⟨_,rays_pieces s c b h x y,fun a v f => ?_⟩
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,coeffFn]
    exact (rays_limit _ _ _ _).mul_const _
  | add _ _ ha hb =>
    obtain ⟨A,hA,h₁⟩ := ha
    obtain ⟨B,hB,h₂⟩ := hb
    refine ⟨fun z a => A z a+B z a,fun z => (hA z).add (hB z),fun a v f => ?_⟩
    simp only [LinearMap.add_apply,map_add]
    exact (h₁ a v f).add (h₂ a v f)
  | mono _ hn ih =>
    obtain ⟨A,hA,h⟩ := ih
    exact ⟨A,fun z => (hA z).mono hn,h⟩

end FlatteningBorderRank.Paths
