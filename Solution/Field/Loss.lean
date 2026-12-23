import Solution.Field.Taylor

/-!
# Pairing opposite affine terms

The loss at the midpoint is a lower bound on the mean of two losses
whenever the midpoint is at least −1. This also controls pairs in
which one endpoint lies in the nonconvex part of the loss.
-/

namespace Solution.Field
open Real
noncomputable section

def loss (x : ℝ) := exp x * x - exp x + 1

lemma loss_deriv (x : ℝ) : HasDerivAt loss (exp x * x) x := by
  unfold loss
  convert ((((hasDerivAt_exp x).mul (hasDerivAt_id' x)).sub (hasDerivAt_exp x)).add_const 1)
    using 1 <;> first | rfl | ring

lemma loss_decreasing {x y : ℝ} (hy : y ≤ 0) (hxy : x ≤ y) : loss y ≤ loss x := by
  have he := mono_pos (f := fun z => loss (-z))
    (fun z => (loss_deriv (-z)).comp z (hasDerivAt_id' z).neg)
    (fun z hz => by simpa using mul_nonneg (exp_pos (-z)).le hz) (neg_nonneg.mpr hy)
    (neg_le_neg hxy)
  simpa using he

lemma loss_increasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : loss x ≤ loss y :=
  mono_pos loss_deriv (fun z hz => mul_nonneg (exp_pos z).le hz) hx hxy

lemma loss_nonneg (x : ℝ) : 0 ≤ loss x := by
  have h : loss 0 = 0 := by norm_num [loss]
  rcases le_total x 0 with h'|h'
  · exact h.symm.le.trans (loss_decreasing le_rfl h')
  · exact h.symm.le.trans (loss_increasing le_rfl h')

lemma loss_slope {x y : ℝ} (h : x ≤ y) : loss x - 46/125*(y-x) ≤ loss y := by
  have hm : Monotone (fun z => loss z + 46/125*z) := by
    apply monotone_of_hasDerivAt_nonneg
      (fun z => (loss_deriv z).add ((hasDerivAt_id' z).const_mul (46/125)))
    intro z
    have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (-1-z)) (exp_pos z).le
    rw [← exp_add, show z+(-1-z) = -1 by ring, exp_neg] at hl
    have he : (exp 1)⁻¹ ≤ 46/125 := by
      rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith only [exp_one_gt_d9]
    change 0 ≤ exp z*z + 46/125*1
    linarith only [hl,he]
  linarith only [hm h]

lemma sinh_chord (x : ℝ) : 2*(cosh x-1) ≤ x*sinh x := by
  have hh := from_zero (f := fun z => z*sinh z - 2*(cosh z-1)) (by norm_num)
    (fun z => ((hasDerivAt_id' z).mul (hasDerivAt_sinh z)).sub
      (((hasDerivAt_cosh z).sub_const 1).const_mul 2))
    (fun z hz => by
      have ht : tanh z ≤ z := by simpa using mono_tail hz
      rw [tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos _)] at ht
      linarith only [ht]) (abs_nonneg x)
  rw [cosh_abs, ← abs_sinh, ← abs_mul, abs_of_nonneg (show 0 ≤ x*sinh x by
    rcases le_total 0 x with h|h
    · exact mul_nonneg h (sinh_nonneg_iff.mpr h)
    exact mul_nonneg_of_nonpos_of_nonpos h (sinh_nonpos_iff.mpr h))] at hh
  exact sub_nonneg.mp hh

lemma loss_center {z : ℝ} (hz : -1 ≤ z) (x : ℝ) :
    2*loss z ≤ loss (z+x) + loss (z-x) := by
  have hb : 0 ≤ (z-1)*(cosh x-1) + x*sinh x := by
    linarith only [sinh_chord x, mul_nonneg (sub_nonneg.mpr hz)
      (sub_nonneg.mpr (one_le_cosh x))]
  rw [cosh_eq,sinh_eq] at hb
  unfold loss
  rw [exp_add, sub_eq_add_neg z x, exp_add]
  linarith only [mul_nonneg (exp_pos z).le hb]

lemma loss_pair (x y : ℝ) :
    loss (max (-1) ((x+y)/2)) ≤ (loss x + loss y)/2 := by
  have h (u v : ℝ) (huv : u ≤ v) (hs : (u+v)/2 ≤ -1) : 2*loss (-1) ≤ loss u + loss v := by
    rcases le_total v (-1) with hv|hv
    · linarith only [loss_decreasing (by norm_num : (-1:ℝ) ≤ 0) (huv.trans hv),
        loss_decreasing (by norm_num : (-1:ℝ) ≤ 0) hv]
    have ht := loss_center (le_refl (-1)) (v+1)
    rw [show -1+(v+1)=v by ring, show -1-(v+1) = -2-v by ring] at ht
    linarith only [ht,loss_decreasing (by linarith only [hv] : -2-v ≤ 0) (by linarith only [hs] : u ≤ -2-v)]
  rcases le_total ((x+y)/2) (-1) with hl|hl
  · rw [max_eq_left hl]
    rcases le_total x y with he|he
    · linarith only [h x y he hl]
    · linarith only [h y x he (by linarith only [hl])]
  rw [max_eq_right hl]
  have ht := loss_center hl ((x-y)/2)
  rw [show (x+y)/2+(x-y)/2=x by ring, show (x+y)/2-(x-y)/2=y by ring] at ht
  linarith only [ht]

end
end Solution.Field
