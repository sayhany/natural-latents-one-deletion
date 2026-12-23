import Solution.Field.Loss

/-!
# A test valid on incomplete support

The log likelihood has a tiny uniform approximation error. We shift
the intercept to make this error one-sided. For a very low intercept
we use a line, so only the second moment of the walk is needed.
-/

namespace Solution.Field
open Real
noncomputable section

def curve (c t : ℝ) := min (1/2) (loss (max (-1) (min c 0 + t)))

lemma curve_cap (c t : ℝ) : curve c t ≤ 1/2 := min_le_left _ _

lemma curve_line {z a c t : ℝ} (hz : -1 ≤ z) (hz' : z ≤ 0) (ha : a ≤ loss z)
    (ha' : a ≤ 1/2) (hc : c ≤ z) (ht : 0 ≤ t) : a-46/125*t ≤ curve c t := by
  rw [curve,min_eq_left (hc.trans hz')]
  apply le_min (by linarith only [ha',ht])
  rcases le_total (c+t) z with hv|hv
  · exact (sub_le_self _ (by positivity)).trans (ha.trans (loss_decreasing hz' (max_le hz hv)))
  rw [max_eq_right (hz.trans hv)]
  linarith only [loss_slope hv,hc,ha]

lemma curve_bound {c t y : ℝ} (ht : 0 ≤ t) (hy : c + t ≤ y)
    (hy' : y ≤ c + t + 2/1000000) : curve c t - 1/1000000 ≤ loss (max (-1) y) := by
  have hl : curve c t ≤ loss (max (-1) (min c 0+t)) := min_le_right _ _
  rcases le_total c 0 with h|h
  · rw [min_eq_left h] at hl
    have he := loss_slope (max_le_max (le_refl (-1)) hy)
    have hv : max (-1) y ≤ max (-1) (c+t) + 2/1000000 := by
      apply max_le
      · linarith only [le_max_left (-1) (c+t)]
      · linarith only [hy',le_max_right (-1) (c+t)]
    linarith only [he,hv,hl]
  rw [min_eq_right h,zero_add,max_eq_right (by linarith only [ht] : -1 ≤ t)] at hl
  linarith only [hl, loss_increasing ht (by linarith only [hy,h,le_max_right (-1) y] :
    t ≤ max (-1) y)]

def center (a b : ℝ) := log a - log b - log (111/100)

def cost (a b : ℝ) := if a = 0 then 1 else loss (center a b)

lemma cost_nn (a b : ℝ) : 0 ≤ cost a b := by
  rw [cost]
  split
  · exact zero_le_one
  exact loss_nonneg _

lemma opposite_bound {a b d e c t : ℝ} (ht : 0 ≤ t)
    (h : a ≠ 0 → d ≠ 0 → c+t ≤ (center a b + center d e)/2 ∧
      (center a b + center d e)/2 ≤ c+t + 2/1000000) :
    curve c t - 1/1000000 ≤ (cost a b + cost d e)/2 := by
  by_cases ha : a = 0
  · rw [cost,if_pos ha]
    linarith only [curve_cap c t,cost_nn d e]
  by_cases hd : d = 0
  · rw [show cost d e = 1 by simp [cost,hd]]
    linarith only [curve_cap c t,cost_nn a b]
  rw [cost,cost,if_neg ha,if_neg hd]
  exact (curve_bound ht (h ha hd).1 (h ha hd).2).trans (loss_pair _ _)

lemma cost_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : b = 0 → a = 0) :
    111/100*(b * cost a b) + log (111/100)*a - 11/100*b = Divergence.δ a b := by
  rw [cost]
  split
  next h => rw [h, Divergence.δ]; ring
  next h =>
    have he : 111/100*b * exp (center a b) = a := by
      unfold center
      rw [exp_sub, exp_sub, exp_log (ha.lt_of_ne (Ne.symm h)),
        exp_log (hb.lt_of_ne (Ne.symm (mt hs h))), exp_log (by norm_num)]
      field_simp [mt hs h]
    rw [loss, ← mul_assoc, mul_add, mul_sub, ← mul_assoc _ (exp _) _, he]
    unfold Divergence.δ center
    ring

lemma log_scale : 104360/1000000 ≤ log (111/100) := by
  rw [le_log_iff_exp_le (by norm_num)]
  have he : (111/100:ℝ)⁻¹ ≤ exp (-(104360/1000000)) := by
    apply le_trans _ (expP_le 3 _)
    norm_num [expP,term,Nat.factorial]
  rw [exp_neg] at he
  exact (inv_le_inv₀ (by norm_num) (exp_pos _)).mp he

end
end Solution.Field
