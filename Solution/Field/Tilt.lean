import Solution.Field.Band

/-!
# The intercept coordinate

Writing the clipped intercept as log(1+r) − 0.4 gives rational
bounds on the curvature of the paired loss and on every cap.
-/

namespace Solution.Field
open Real
noncomputable section

def tilt (c : ℝ) := exp (c+2/5)-1

lemma tilt_lower {c : ℝ} (h : -(63/100) ≤ c) : -(21/100) ≤ tilt c := by
  have he := expP_le 1 (-(23/100))
  norm_num [expP,term,Nat.factorial] at he
  unfold tilt
  linarith only [he,exp_le_exp.mpr (by linarith only [h] : -(23/100) ≤ c+2/5)]

lemma tilt_upper {c : ℝ} (h : c ≤ 0) : tilt c ≤ 1/2 := by
  have he := expP_le 1 (-(2/5))
  norm_num [expP,term,Nat.factorial] at he
  rw [exp_neg] at he
  have hh : exp (2/5) ≤ 3/2 := by
    rw [← inv_le_inv₀ (by norm_num) (exp_pos _)]
    linarith only [he]
  unfold tilt
  linarith only [hh,exp_le_exp.mpr (by linarith only [h] : c+2/5 ≤ 2/5)]

lemma tilt_low {c : ℝ} (h : c ≤ -(63/100)) : tilt c ≤ -(41/200) := by
  have he := expP_sign 4 (by norm_num : (0:ℝ) ≤ 23/100)
  norm_num [expP,term,Nat.factorial] at he
  unfold tilt
  linarith only [he,exp_le_exp.mpr (by linarith only [h] : c+2/5 ≤ -(23/100))]

lemma tilt_shift {c : ℝ} (hc : -(63/100) ≤ c) :
    tilt c-2/5-2/3*(tilt c)^2 ≤ c := by
  let x := c+2/5
  have hx : exp x-1-2/3*(exp x-1)^2 ≤ x := by
    rcases le_total x 0 with h|h
    · have he := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
      rw [sinh_eq,neg_neg,exp_neg] at he
      have hs := mul_le_mul_of_nonneg_right he (exp_pos x).le
      have hp := tilt_lower hc
      change -(21/100) ≤ exp x - 1 at hp
      apply le_of_mul_le_mul_right _ (exp_pos x)
      linarith only [hs,inv_mul_cancel₀ (exp_pos x).ne',
        mul_nonneg (by linarith only [hp] : 0 ≤ exp x - 3/4) (sq_nonneg (exp x-1))]
    have he := log_ratio (b := 1) (by norm_num) (one_le_exp_iff.mpr h)
    rw [one_div,log_inv,log_exp] at he
    apply le_of_mul_le_mul_right _ (by positivity : 0 < exp x + 1)
    linarith only [he,mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr h)) (sq_nonneg (exp x-1)),sq_nonneg (exp x-1)]
  unfold tilt
  unfold x at hx
  linarith only [hx]

lemma Band.support_le (j : Band) (i : Side) {c : ℝ} (hc : -(63/100) ≤ c) (s : ℝ) :
    j.support i (tilt c) s ≤ j.intercept i + i.slope*(s+c) := by
  unfold support
  linarith only [mul_le_mul_of_nonneg_left (tilt_shift hc) i.bounds.1]

lemma curvature_nn {r : ℝ} (hr : -(21/100) ≤ r) : 0 ≤ curvature r := by
  unfold curvature
  linarith only [hr]

lemma curvature_le {c : ℝ} (hc : -(63/100) ≤ c) :
    curvature (tilt c) ≤ exp c*(c+1)/2 := by
  have he : 67/100 ≤ exp (-(2/5)) := by
    apply le_trans _ (expP_le 2 _)
    norm_num [expP,term,Nat.factorial]
  have h := mul_le_mul_of_nonneg_right he (exp_pos (c+2/5)).le
  rw [← exp_add,show -(2/5)+(c+2/5)=c by ring] at h
  have ht := loss_nonneg (c+2/5)
  unfold loss at ht
  unfold curvature tilt
  linarith only [mul_le_mul_of_nonneg_right h (by linarith only [hc] : 0 ≤ c+1), ht]

lemma curvature_shift {c s : ℝ} (hc : -(63/100) ≤ c) (hs : 0 ≤ s) :
    curvature (tilt (min c 0)) + 21/50*s ≤ exp (c+s)*(c+s+1)/2 := by
  apply le_trans _ (curvature_le (by linarith only [hc,hs]))
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp s) (exp_pos (c+2/5)).le
  rw [← exp_add,show c+2/5+s=c+s+2/5 by ring] at he
  have ht := mul_le_mul_of_nonneg_right (tilt_lower hc) hs
  have hu := exp_le_exp.mpr (add_le_add_left (min_le_left c 0) (2/5))
  unfold curvature tilt at *
  linarith only [ht,he,hu,hs]

end
end Solution.Field
