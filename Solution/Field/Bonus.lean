import Solution.Field.Regimes
import Solution.Field.Tangent

/-!
# The paired loss with a quartic correction

If both corners occur, the surplus in the midpoint inequality
controls the linear form. A tangent to the loss of a single
remaining corner pays the same correction with a different cap.
-/

namespace Solution.Field
open Real
noncomputable section

lemma cosh_second (v : ℝ) : v^2 ≤ 2*(cosh v-1) := by
  have he := Real.cosh_two_mul (v/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cosh_sq] at he
  have ht : (v/2)^2 ≤ sinh (v/2) ^ 2 := by
    rw [sq_le_sq, abs_sinh]
    exact self_le_sinh_iff.mpr (abs_nonneg _)
  linarith only [ht, he]


lemma both_present {c s : ℝ} (hc : -(63/100) ≤ c) (hs : 0 ≤ s) (v : ℝ) :
    loss (min c 0+s) + (curvature (tilt (min c 0))+21/50*s)*v^2 ≤
      (loss (c+s+v) + loss (c+s-v))/2 := by
  have he : loss (min c 0+s) ≤ loss (c+s) := by
    rcases le_total c 0 with hv|hv
    · rw [min_eq_left hv]
    rw [min_eq_right hv,zero_add]
    exact loss_increasing hs (le_add_of_nonneg_left hv)
  have hz := curvature_shift hc hs
  have hb : (c+s+1)/2*v^2 ≤ (c+s-1)*(cosh v-1) + v*sinh v := by
    linarith only [sinh_chord v,mul_le_mul_of_nonneg_left (cosh_second v)
      (by linarith only [hc,hs] : 0 ≤ c+s+1)]
  rw [cosh_eq,sinh_eq] at hb
  unfold loss at *
  rw [exp_add (c+s) v,sub_eq_add_neg (c+s) v,exp_add (c+s) (-v)]
  linarith only [he,mul_le_mul_of_nonneg_left hb (exp_pos (c+s)).le,
    mul_le_mul_of_nonneg_right hz (sq_nonneg v)]

lemma cost_lower {a b z : ℝ} (ha : a ≠ 0) (hl : z ≤ center a b)
    (hu : center a b ≤ z + 2/1000000) :
    loss z - 1/1000000 ≤ cost a b := by
  rw [cost,if_neg ha]
  linarith only [loss_slope hl,hu]


lemma paired_center {c s v a b p q : ℝ} (hc : -(63/100) ≤ c) (hs : 0 ≤ s)
    (ha : a ≠ 0) (hp : p ≠ 0)
    (h : c+s+v ≤ center a b ∧ center a b ≤ c+s+v+2/1000000)
    (h' : c+s-v ≤ center p q ∧ center p q ≤ c+s-v+2/1000000) :
    loss (min c 0 + s) + (curvature (tilt (min c 0))+21/50*s)*v^2 - 1/1000000 ≤
      (cost a b + cost p q)/2 := by
  linarith only [cost_lower ha h.1 h.2,cost_lower hp h'.1 h'.2,both_present hc hs v]

lemma wide_cost {u c s v a b p q t : ℝ} (hc : -(63/100) ≤ c) (hs : 0 ≤ s) (ht : t^2 ≤ 1)
    (h : a ≠ 0 → c+s+v ≤ center a b ∧ center a b ≤ c+s+v+2/1000000)
    (h' : p ≠ 0 → c+s-v ≤ center p q ∧ center p q ≤ c+s-v+2/1000000) :
    base .wide u c s + wideBonus (tilt (min c 0)) (t*v) - 1/1000000 ≤ (cost a b + cost p q)/2 := by
  have hr := tilt_lower (c := min c 0) (le_min hc (by norm_num))
  have hh : base .wide u c s + wideBonus (tilt (min c 0)) (t*v) ≤ 1/2 := by
    rw [base]
    have he := (capLoss_le_ceiling .wide u (min c 0) s).trans (min_le_left _ _)
    rw [roof] at he
    linarith only [he,wide_fee hr (t*v)]
  by_cases ha : a = 0
  · rw [cost,if_pos ha]
    linarith only [hh,cost_nn p q]
  by_cases hp : p = 0
  · rw [show cost p q = 1 by simp [cost,hp]]
    linarith only [hh,cost_nn a b]
  rw [base]
  linarith only [capLoss_le .wide u (min c 0) s,wide_shift hr ht v,
    paired_center hc hs ha hp (h ha) (h' hp),mul_nonneg hs (sq_nonneg v)]

lemma single_corner (j : Band) {u c s v a b : ℝ} (hc : -(63/100) ≤ c)
    (h : a ≠ 0 → c+s+v ≤ center a b) :
    base (.part j) u c s + j.fee v ≤ (cost a b + 1)/2 := by
  have h₀ : -(63/100) ≤ min c 0 := le_min hc (by norm_num)
  rw [base]
  apply le_trans (add_le_add_left (capLoss_le_ceiling _ _ _ _) _)
  by_cases ha : a = 0
  · rw [cost,if_pos ha,ceiling]
    apply le_trans (add_le_add_left (min_le_left _ _) _)
    rw [roof]
    linarith only [j.quad v]
  rw [cost,if_neg ha,ceiling]
  apply le_trans (add_le_add_left (min_le_right _ _) _)
  obtain ⟨i,hi⟩ := envelope_at (.part j) (tilt (min c 0)) s
  rw [hi,line]
  have he : s+min c 0 ≤ center a b-v := by linarith only [h ha,min_le_left c 0]
  linarith only [j.tangent i (center a b) v,j.support_le i h₀ s,
    mul_le_mul_of_nonneg_left he i.bounds.1]

lemma paired_band (j : Band) {u c s : ℝ} (hu : 0 ≤ u) (hc : -(63/100) ≤ c)
    (hs : 0 ≤ s) (v : ℝ) :
    capLoss (.part j) u c s + j.fee v ≤
      loss (c+s) + (curvature (tilt c)+21/50*s)*v^2 := by
  rw [capLoss]
  split
  · have ht : 0 ≤ min s (7/20*u) := le_min hs (by positivity)
    rw [penalty]
    linarith only [j.fee_le (tilt_lower hc) ht v,
      mul_le_mul_of_nonneg_right (min_le_left s (7/20*u)) (sq_nonneg v)]
  next he =>
    have hl : 3/5 < c+s := by
      by_contra! h
      exact he ((upper_center (by linarith only [hc,hs]) h).trans (band_floor _ _ _))
    have ha : j.rates.a ≤ curvature (tilt c)+21/50*s := by
      unfold curvature tilt
      linarith only [add_one_le_exp (c+2/5),j.pos.2,hl,hc]
    rw [Band.fee,bonus]
    linarith only [not_le.mp he,mul_le_mul_of_nonneg_right ha (sq_nonneg v),
      mul_nonneg j.pos.1.le (show 0 ≤ v^4 by positivity)]

lemma band_cost (j : Band) {u c s v a b p q : ℝ} (hu : 0 ≤ u) (hc : -(63/100) ≤ c) (hs : 0 ≤ s)
    (h : a ≠ 0 → c+s+v ≤ center a b ∧ center a b ≤ c+s+v+2/1000000)
    (h' : p ≠ 0 → c+s-v ≤ center p q ∧ center p q ≤ c+s-v+2/1000000) :
    base (.part j) u c s + j.fee v - 1/1000000 ≤ (cost a b + cost p q)/2 := by
  by_cases ha : a = 0
  · rw [cost,if_pos ha]
    have he := single_corner j (u := u) (a := p) (b := q) (v := -v) hc (fun hp => by
      rw [← sub_eq_add_neg]; exact (h' hp).1)
    rw [show j.fee (-v) = j.fee v by unfold Band.fee bonus; ring] at he
    linarith only [he]
  by_cases hp : p = 0
  · rw [show cost p q = 1 by simp [cost,hp]]
    linarith only [single_corner j (u := u) (a := a) (b := b) (v := v) hc (fun h₁ => (h h₁).1)]
  rw [base]
  linarith only [paired_band j (c := min c 0) hu (le_min hc (by norm_num)) hs v,
    paired_center hc hs ha hp (h ha) (h' hp)]

end
end Solution.Field
