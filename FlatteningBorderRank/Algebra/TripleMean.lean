module

public import FlatteningBorderRank.Algebra.TripleAngles
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # The order-dependent lower bound for three signed powers -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset Filter Topology Real

variable {d : ℕ}

def tripleR (d : ℕ) (h : ℝ) := 3 - 4 * √(((1+h)/2)^d) + 2*h^d

def tripleM (d : ℕ) := sInf (tripleR d '' Set.Icc (0:ℝ) 1)

theorem tripleM_min (d : ℕ) :
    IsLeast (tripleR d '' Set.Icc (0:ℝ) 1) (tripleM d) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (show ContinuousOn (tripleR d) (Set.Icc 0 1) by unfold tripleR; fun_prop)
  have hl : IsLeast (tripleR d '' Set.Icc (0:ℝ) 1) (tripleR d x) :=
    ⟨⟨_,hx,rfl⟩, by rintro _ ⟨y,hy,rfl⟩; exact hm hy⟩
  rwa [tripleM,hl.csInf_eq]

theorem tripleM_one (d : ℕ) : tripleM d ≤ 1 := by
  have h := (tripleM_min d).2 (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr zero_le_one))
  norm_num [tripleR] at h
  exact h

theorem tripleM_diag (d : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (π/4)) :
    tripleM d ≤ tripleF d x x := by
  obtain ⟨ha,hb⟩ := hx
  have hc : 0 ≤ cos (x+x) := cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  have he : tripleR d (cos (x+x)) = tripleF d x x := by
    have h₁ : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
    have h₂ : (1+cos (x+x))/2 = cos x ^ 2 := by rw [← two_mul, cos_two_mul]; ring
    rw [tripleR, h₂, ← pow_mul, mul_comm 2 d, pow_mul, sqrt_sq (pow_nonneg h₁ _)]
    unfold tripleF; ring
  exact (tripleM_min d).2 ⟨_,⟨hc,cos_le_one _⟩,he⟩

theorem tripleM_mono {n : ℕ} (hn : 0 < n) (hd : n ≤ d) : tripleM n ≤ tripleM d := by
  obtain ⟨h,⟨ha,hb⟩,he⟩ := (tripleM_min d).1
  let r := (d : ℝ)/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : 1 ≤ r := (one_le_div hn').mpr (by exact_mod_cast hd)
  have hr' : 0 < r := by linarith
  have hp (x : ℝ) (hx : 0 ≤ x) : (x ^ r) ^ n = x ^ d := by
    rw [← rpow_mul_natCast hx, show r * n = d from div_mul_cancel₀ _ hn'.ne', rpow_natCast]
  have hx : h ^ r ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,rpow_le_one ha hb hr'.le⟩
  have hm := (tripleM_min n).2 (Set.mem_image_of_mem _ hx)
  have hc := (convexOn_rpow hr).2 (show (1:ℝ) ∈ Set.Ici 0 from zero_le_one)
    (show h ∈ Set.Ici 0 from ha) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, one_rpow] at hc
  have hle : ((1+h)/2) ^ r ≤ (1+h^r)/2 := by
    rw [show (1+h)/2 = 1/2*(1:ℝ)+1/2*h by ring]; linarith
  rw [← he, tripleR]
  rw [tripleR,hp h ha] at hm
  have ht := pow_le_pow_left₀ (by positivity) hle n
  rw [hp _ (by positivity)] at ht
  linarith [sqrt_le_sqrt ht]

theorem tripleM_numeric : 60915/100000 < tripleM 18 := by
  let f := fun x : ℝ => 3 - 4*((1+x)/2)^9 + 2*x^18
  have hf (x : ℝ) (hx : 0 ≤ x) : tripleR 18 x = f x := by
    rw [tripleR,show (18:ℕ) = 9*2 by decide,pow_mul,sqrt_sq (by positivity)]
  obtain ⟨x,hx,he⟩ := (tripleM_min 18).1
  rw [← he, hf x hx.1]
  rcases hx.1.eq_or_lt with hx'|ha
  · rw [← hx']; norm_num [f]
  rcases hx.2.eq_or_lt with hx'|hb
  · rw [hx']; norm_num [f]
  have hm : IsLocalMin f x := by
    refine IsMinOn.isLocalMin (s := Set.Icc 0 1) ?_ (Icc_mem_nhds ha hb)
    intro y hy
    change f x ≤ f y
    rw [← hf y hy.1, ← hf x ha.le, he]
    exact (tripleM_min 18).2 ⟨y,hy,rfl⟩
  have hd : HasDerivAt f (18 * (2*x^17 - ((1+x)/2)^8)) x := by
    convert ((((((hasDerivAt_id' x).const_add 1).div_const 2).pow 9).const_mul 4).const_sub 3).add
      (((hasDerivAt_id' x).pow 18).const_mul 2) using 1
    norm_num
    ring
  have h : 2*x^17 = ((1+x)/2)^8 := by linarith [hm.hasDerivAt_eq_zero hd]
  let g := fun a : ℝ => 2*a^9*(a / ((1+a)/2))^8
  have hg : MonotoneOn g (Set.Ici (0:ℝ)) := by
    intro a ha b hb hab
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    unfold g
    have hu : a/((1+a)/2) ≤ b/((1+b)/2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    gcongr
  have hxg : g x = 1 := by
    unfold g
    rw [div_pow, ← mul_div_assoc, mul_assoc, ← pow_add, h, div_self (by positivity)]
  have hl : 948283/1000000 ≤ x := by
    by_contra! hh
    have := hg (Set.mem_Ici.mpr ha.le) (by norm_num : (948283:ℝ)/1000000 ∈ Set.Ici 0) hh.le
    rw [hxg] at this; norm_num [g] at this
  have hr : x ≤ 948284/1000000 := by
    by_contra! hh
    have := hg (by norm_num : (948284:ℝ)/1000000 ∈ Set.Ici 0) (Set.mem_Ici.mpr ha.le) hh.le
    rw [hxg] at this; norm_num [g] at this
  have hu : ((1+x)/2)^9 ≤ ((1+(948284:ℝ)/1000000)/2)^9 := by gcongr
  have hv := pow_le_pow_left₀ (by norm_num) hl 18
  unfold f
  linarith only [hu,hv]

end FlatteningBorderRank.RealExample
