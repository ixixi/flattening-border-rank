module

public import FlatteningBorderRank.Algebra.TripleCost

/-! # Detecting one separated slot in a short sum of three products -/

@[expose] public section
noncomputable section
namespace FlatteningBorderRank.RealExample
open SimApprox Finset

variable {d : ℕ} {w : Fin 3 → ℝ} {v : Fin 3 → Fin d → Circle} {E : ℝ}

/-- Correlation restricted to a set of slots. -/
def tripleDot (x y : Fin d → Circle) (S : Finset (Fin d)) : ℝ :=
  ∏ i ∈ S, along (x i) (y i)

theorem tripleDot_comm (x y : Fin d → Circle) (S : Finset (Fin d)) :
    tripleDot x y S = tripleDot y x S :=
  prod_congr rfl fun i _ => by unfold along; ring

@[simp] theorem tripleDot_self (x : Fin d → Circle) (S : Finset (Fin d)) :
    tripleDot x x S = 1 := prod_eq_one (fun _ _ => dir_unit _)

theorem tripleDot_le (x y : Fin d → Circle) (S : Finset (Fin d)) :
    |tripleDot x y S| ≤ 1 := by
  rw [tripleDot, abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)
  rw [abs_le]
  constructor <;> nlinarith [along_across_sq (x i) (y i), sq_nonneg (across (x i) (y i))]

theorem tripleTest (hE : 0 ≤ E) (he : sqF (weightedSum w v) ≤ E^2)
    (S : Finset (Fin d)) (x y : Fin d → Circle) :
    |∑ j, w j * (tripleDot (v j) x S * tripleDot (v j) y Sᶜ)| ≤ E := by
  let z (i : Fin d) := if i ∈ S then x i else y i
  have ht (j) : tripleDot (v j) x S * tripleDot (v j) y Sᶜ = capCorr (capAtom (v j)) z := by
    rw [capCorr_atom, ← prod_mul_prod_compl S]
    congr 1
    · exact prod_congr rfl (fun i hi => by simp [z, hi])
    · exact prod_congr rfl (fun i hi => by simp [z, mem_compl.mp hi])
  have h : (∑ j, w j * (tripleDot (v j) x S * tripleDot (v j) y Sᶜ)) =
      capCorr (weightedSum w v) z := by
    simp only [ht, capCorr, weightedSum, capAtom, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  rw [h]
  let Y := weightedSum w v
  have hn : 0 ≤ sqF (Y - capCorr Y z • capAtom z) := by
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  rw [capAtom_error] at hn
  change sqF Y ≤ _ at he
  rw [abs_le]
  constructor <;> nlinarith

/-- The test uses a difference on each side, cancelling a different term there. -/
theorem tripleCut (hE : 0 ≤ E) (he : sqF (weightedSum w v) ≤ E^2)
    (S : Finset (Fin d)) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    |w j| * (1 - tripleDot (v j) (v i) S ^ 2) * (1 - tripleDot (v j) (v k) Sᶜ ^ 2) ≤ 4*E := by
  let a := tripleDot (v j) (v i) S
  let b := tripleDot (v j) (v k) Sᶜ
  let F (p q : Fin 3) (l : Fin 3) := w l * (tripleDot (v l) (v p) S * tripleDot (v l) (v q) Sᶜ)
  have hu (p q : Fin 3) (t : ℝ) (ht : |t| ≤ 1) : |∑ l, t * F p q l| ≤ E := by
    rw [← mul_sum, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (tripleTest hE he S _ _)
  have ha : |a| ≤ 1 := tripleDot_le _ _ _
  have hb : |b| ≤ 1 := tripleDot_le _ _ _
  have h := abs_sub _ _ |>.trans (add_le_add (hu j j 1 (by simp)) (hu i j a ha))
  have g := abs_sub _ _ |>.trans (add_le_add (hu j k b hb) (hu i k (a*b)
    (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha)))
  have e := abs_sub _ _ |>.trans (add_le_add h g)
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, sum_eq_single j] at e
  · simp only [F, tripleDot_self] at e
    have eq : 1*(w j*(1*1))-a*(w j*(a*1))-(b*(w j*(1*b))-a*b*(w j*(a*b))) =
        w j * (1-a^2) * (1-b^2) := by ring
    rw [eq, abs_mul, abs_mul] at e
    have pa : 0 ≤ 1-a^2 := by nlinarith [sq_abs a, abs_nonneg a]
    have pb : 0 ≤ 1-b^2 := by nlinarith [sq_abs b, abs_nonneg b]
    rw [abs_of_nonneg pa, abs_of_nonneg pb] at e
    exact e.trans_eq (by ring)
  · intro l _ hl
    have : l = i ∨ l = k := by omega
    rcases this with rfl|rfl
    · simp only [F, a, tripleDot_self, tripleDot_comm (v l) (v j) S]
      ring
    · simp only [F, b, tripleDot_self, tripleDot_comm (v l) (v j) Sᶜ]
      ring
  · simp

theorem tripleDot_sep {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4)
    (he : sqF (weightedSum w v) ≤ (r^6)^2) (hw : ∀ j, |w j| ≤ 1)
    (hs : 2+2*r ≤ ∑ j, |w j|) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    3*r^2 ≤ 1 - tripleDot (v i) (v j) univ ^ 2 := by
  have reord (f : Fin 3 → ℝ) : ∑ l, f l = f i + f j + f k := by
    have h : ({i,j,k} : Finset (Fin 3)) = univ := by
      ext l
      simp only [mem_insert, mem_singleton, mem_univ, iff_true]
      omega
    rw [← h, sum_insert (by simp [hij,hik]), sum_insert (by simp [hjk]), sum_singleton, add_assoc]
  have test (x : Fin 3) :
      |w x * ∑ l, w l * tripleDot (v l) (v x) univ| ≤ r^6 := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hw x)).trans
    simpa [tripleDot] using tripleTest (by positivity) he univ (v x) (v x)
  have h := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (test i) (test j))) (test k))
  rw [reord, reord, reord, tripleDot_self, tripleDot_self, tripleDot_self,
    tripleDot_comm (v k) (v i), tripleDot_comm (v k) (v j), tripleDot_comm (v j) (v i)] at h
  have g : |w i^2 + w j^2 + 2*w i*w j*tripleDot (v i) (v j) univ - w k^2| ≤ 3*r^6 := by
    convert h using 2 <;> ring
  rw [reord] at hs
  have h₁ : 4*r^2 ≤ (|w i|+|w j|)^2 - |w k|^2 := by
    have h' : 2*r ≤ |w i|+|w j|-|w k| := by linarith [hw k]
    nlinarith [mul_nonneg (show 0 ≤ |w i|+|w j|-|w k| by linarith) (abs_nonneg (w k))]
  have h₂ : 4*r^2 ≤ |w k|^2 - (|w i|-|w j|)^2 := by
    have h' : 2*r ≤ |w k|+|w i|-|w j| := by linarith [hw j]
    have h'' : 2*r ≤ |w k|-|w i|+|w j| := by linarith [hw i]
    nlinarith [mul_le_mul h' h'' (by positivity) (by linarith)]
  have hsmall : 3*r^6 ≤ r^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hr' 4) (sq_nonneg r)]
  let t := tripleDot (v i) (v j) univ
  have hle : |2*w i*w j*t| ≤ 2*|w i| *|w j| - 7/2*r^2 := by
    dsimp [t]
    rw [abs_le]
    rw [abs_le] at g
    have hi := sq_abs (w i)
    have hj := sq_abs (w j)
    have hk := sq_abs (w k)
    constructor <;> linarith only [hi,hj,hk,g,h₁,h₂,hsmall]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hle
  have ht : |t| ≤ 1 := tripleDot_le _ _ _
  have hmul := mul_le_mul_of_nonneg_right
    (show |w i| *|w j| ≤ 1 from (mul_le_of_le_one_right (abs_nonneg _) (hw j)).trans (hw i))
    (sub_nonneg.mpr ht)
  have hbt : 7/2*r^2 ≤ 2*(1-|t|) := by nlinarith
  have hb : |t| ≤ 1-7/4*r^2 := by linarith
  change _ ≤ 1-t^2
  rw [← sq_abs t]
  nlinarith only [mul_self_le_mul_self (abs_nonneg t) hb, sq_nonneg r,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hr' 2) (sq_nonneg r)]

end FlatteningBorderRank.RealExample
