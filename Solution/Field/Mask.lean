import Solution.Field.Fair
import Solution.Field.Budget

/-!
# A product law as a mixture of uniform subcubes

A biased sign is a mixture of its favored value and a fair sign.
Draw a mask independently at each site to select the fair coordinates.
Their expected number is the dimension less the sum of absolute biases.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

def selector (p : Bit → ℝ) (m : Bit) :=
  if m = 0 then |p 0 - p 1| else 1 - |p 0 - p 1|

def selectBit (p : Bit → ℝ) (m u : Bit) := if m = 0 then favored p else u

def hit (p : Bit → ℝ) (m u x : Bit) : ℝ := if selectBit p m u = x then 1 else 0

lemma selector_pmf {p : Bit → ℝ} (hp : IsPMF p) : IsPMF (selector p) := by
  refine ⟨fun m => ?_, ?_⟩
  · rw [selector]
    split
    · exact abs_nonneg _
    apply sub_nonneg.mpr
    exact abs_le.mpr (by constructor <;> linarith only [bit_mass hp,hp.nonneg 0,hp.nonneg 1])
  norm_num [mass, Fin.sum_univ_two, selector]

lemma bit_select {p : Bit → ℝ} (hp : IsPMF p) (x : Bit) :
    ∑ m, selector p m * (∑ u, 1/2 * hit p m u x) = p x := by
  have hm := bit_mass hp
  rcases le_or_gt (p 1) (p 0) with h|h
  · fin_cases x <;>
      norm_num [Fin.sum_univ_two, selector, hit, selectBit, favored, h,
        abs_of_nonneg (sub_nonneg.mpr h)] <;> linarith only [hm]
  fin_cases x <;>
    norm_num [Fin.sum_univ_two, selector, hit, selectBit, favored, not_le.mpr h,
      abs_of_nonpos (sub_nonpos.mpr h.le)] <;> linarith only [hm]

variable {n : ℕ} {q : Fin n → Bit → ℝ}

def maskLaw (q : Fin n → Bit → ℝ) := tensor (fun i => selector (q i))

lemma mask_pmf (hq : ∀ i, IsPMF (q i)) : IsPMF (maskLaw q) :=
  tensor_pmf fun i => selector_pmf (hq i)

def draw (q : Fin n → Bit → ℝ) (m u : Cube n) : Cube n := fun i => selectBit (q i) (m i) (u i)

lemma hit_word (q : Fin n → Bit → ℝ) (m u x : Cube n) :
    ∏ i, hit (q i) (m i) (u i) (x i) = if draw q m u = x then 1 else 0 := by
  by_cases h : ∀ i, draw q m u i = x i
  · rw [if_pos (funext h)]
    exact prod_eq_one fun i _ => if_pos (h i)
  obtain ⟨i, hi⟩ := not_forall.mp h
  rw [if_neg (fun he => hi (congrFun he i))]
  exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma tensor_mean (q f : Fin n → Bit → ℝ) :
    ∑ x, tensor q x * ∏ i, f i (x i) = ∏ i, ∑ b, q i b * f i b := by
  simp only [tensor, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => q i b * f i b)).symm

lemma draw_mass (hq : ∀ i, IsPMF (q i)) (x : Cube n) :
    ∑ m, maskLaw q m * ∑ u, fair n u *
      (if draw q m u = x then 1 else 0) = tensor q x := by
  simp only [← hit_word]
  have h (m : Cube n) :=
    tensor_mean (fun _ => fun _ => 1/2) (fun i a => hit (q i) (m i) a (x i))
  unfold fair
  simp_rw [h]
  unfold maskLaw
  rw [tensor_mean _ (fun i d => ∑ a, 1/2 * hit (q i) d a (x i))]
  simp only [fun i => bit_select (hq i), tensor]

lemma draw_mean (hq : ∀ i, IsPMF (q i)) (f : Cube n → ℝ) :
    ∑ x, tensor q x * f x = ∑ m, maskLaw q m * ∑ u, fair n u * f (draw q m u) := by
  simp_rw [← draw_mass hq]
  simp only [sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  simp

def live (m : Cube n) := univ.filter fun i => m i ≠ 0

lemma live_sum (m : Cube n) :
    ((live m).card:ℝ) = ∑ i, if m i = 1 then (1:ℝ) else 0 := by
  have h (i : Fin n) : m i ≠ 0 ↔ m i = 1 := by
    generalize m i = b
    fin_cases b <;> simp
  simp [live,h]

lemma mean_live (hq : ∀ i, IsPMF (q i)) :
    ∑ m, maskLaw q m * ((live m).card:ℝ) = (n:ℝ) - bias q := by
  have he (i : Fin n) : (∑ m, maskLaw q m * (if m i = 1 then 1 else 0)) =
      selector (q i) 1 := by
    rw [← marg_tensor (fun k => selector_pmf (hq k)) i]
    simp [marg, push, ← sum_filter, maskLaw, coordinateView]
    rfl
  simp only [live_sum, mul_sum]
  rw [sum_comm]
  simp_rw [he]
  simp [selector, sum_sub_distrib, bias]

end
end Solution.Field
