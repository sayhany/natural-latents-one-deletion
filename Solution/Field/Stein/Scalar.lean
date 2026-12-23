import Solution.Field.Loss

/-!
# A polynomial majorant for the gain below the cap

Write the intercept as log(1+r) − 0.4. The tangent to the gain
at a nearby slope and a quadratic bound on (1+r) log(1+r) produce
a majorant quadratic in r and affine in the free fraction.
-/

namespace Solution.Field.Stein
open stoch_to_det Signals Finset Real
noncomputable section

lemma slope_mono {x y : ℝ} (hx : -1 ≤ x) (hl : x ≤ y) :
    exp x * x ≤ exp y * y := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add, show y+(x-y)=x by ring] at he
  linarith only [he, mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hl)) (sub_nonneg.mpr hx)]

lemma supporting {x y : ℝ} (hx : -1 ≤ x) (hy : -1 ≤ y) :
    loss x + (y-x)*(exp x*x) ≤ loss y := by
  have hc := (continuous_iff_continuousAt.mpr fun z => (loss_deriv z).continuousAt).continuousOn
    (s := Set.Icc (min x y) (max x y))
  rcases lt_trichotomy x y with hl|rfl|hr
  · rw [min_eq_left hl.le, max_eq_right hl.le] at hc
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope loss _ hl hc (fun z _ => loss_deriv z)
    have hd := (div_eq_iff (sub_pos.mpr hl).ne').mp he.symm
    linarith only [hd, mul_le_mul_of_nonneg_left (slope_mono hx hz.1.le) (sub_pos.mpr hl).le]
  · simp
  · rw [min_eq_right hr.le, max_eq_left hr.le] at hc
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope loss _ hr hc (fun z _ => loss_deriv z)
    have hd := (div_eq_iff (sub_pos.mpr hr).ne').mp he.symm
    linarith only [hd, mul_le_mul_of_nonneg_left (slope_mono (hy.trans hz.1.le) hz.2.le)
      (sub_pos.mpr hr).le]

lemma entropy_curve {x : ℝ} (hx : x ≤ 2/5) : 2/5 * (exp x - 1)^2 ≤ loss x := by
  rcases le_total x 0 with hn|hp
  · have hd := from_zero (f := fun z => loss (-z) - 2/5 * (exp (-z) - 1)^2)
      (by norm_num [loss]) (fun z => ((loss_deriv (-z)).sub
        ((((hasDerivAt_exp (-z)).sub_const 1).pow 2).const_mul (2/5))).comp z
        (hasDerivAt_id' z).neg)
      (fun z hz => by
        norm_num
        nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-z)) (exp_pos (-z)).le,
          mul_nonneg hz (exp_pos (-z)).le]) (neg_nonneg.mpr hn)
    rw [neg_neg] at hd
    exact sub_nonneg.mp hd
  have hu : exp x ≤ 3/2 := by
    have he := expP_le 1 (-(2/5))
    norm_num [expP,term,Nat.factorial] at he
    rw [exp_neg] at he
    apply (exp_le_exp.mpr hx).trans
    rw [← inv_le_inv₀ (by norm_num) (exp_pos _)]
    linarith only [he]
  have he := log_ratio (b := 1) (by norm_num) (one_le_exp_iff.mpr hp)
  rw [one_div,log_inv,log_exp] at he
  apply le_of_mul_le_mul_left _ (show 0 < exp x + 1 by positivity)
  rw [loss]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos x).le,
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (exp x-1))]

def major (s : ℝ) := expP 7 s + 167/100 * term 8 s

lemma major_upper {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 63/20) : exp s ≤ major s := by
  rcases hs.eq_or_lt with rfl|hp
  · norm_num [major,term]
  let f := fun z => exp (-z) * major z
  have hd (z : ℝ) : HasDerivAt f
      (exp (-z) * (expP 6 z + 167/100 * term 7 z - major z)) z := by
    have he := ((hasDerivAt_exp (-z)).comp z (hasDerivAt_id' z).neg).mul
      ((dexpP 6 z).add ((dterm 7 z).const_mul (167/100)))
    convert he using 1 <;> first | rfl | simp only [major, Pi.add_apply, Function.comp_apply]; ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f _ hp hc.continuousOn (fun z _ => hd z)
  have hv : 0 ≤ expP 6 z + 167/100 * term 7 z - major z := by
    rw [major, show expP 7 z = expP 6 z + term 7 z from rfl]
    norm_num [term,Nat.factorial]
    nlinarith only [pow_nonneg hz.1.le 7,mul_le_mul_of_nonneg_right (hz.2.le.trans hu) (show 0 ≤ z^7 from pow_nonneg hz.1.le _)]
  have hf := mul_nonneg (exp_pos (-z)).le hv
  rw [he] at hf
  have ht := sub_nonneg.mp ((le_div_iff₀ (sub_pos.mpr hp)).mp (show 0 ≤ _ from hf) |>.trans'
    (zero_mul _).symm.le)
  have hz' : f 0 = 1 := by norm_num [f,major,term]
  rw [hz'] at ht
  simpa only [f, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, mul_one] using
    mul_le_mul_of_nonneg_left ht (exp_pos s).le

lemma exp_factor : exp (-(2/5)) ≤ 670321/1000000 := by
  have he := expP_sign 8 (by norm_num : (0:ℝ) ≤ 2/5)
  norm_num [expP,term,Nat.factorial] at he
  linarith only [he]

def bracket (t h r : ℝ) :=
  1 - t + h*t + r*(h-t+h*t) - 2/5*(1-h)*r^2

lemma bracket_le {x t h : ℝ} (hx : x ≤ 2/5) (hh : h ≤ 1)
    (hl : -1 ≤ x+t) (hl' : -1 ≤ x+t-h) :
    1-loss (x+t-h) ≤ exp t * bracket t h (exp x-1) := by
  have he := supporting hl hl'
  have hn := mul_le_mul_of_nonneg_left (entropy_curve hx)
    (mul_nonneg (exp_pos t).le (sub_nonneg.mpr hh))
  rw [loss, exp_add] at he
  rw [loss] at hn
  unfold bracket
  linarith only [he,hn]

def gain (u w z r : ℝ) :=
  670321/1000000 * major (7/20*w*z) *
    bracket (7/20*w*z-2/5) (7/20*(w-u)*z) r - 1/2

lemma gain_bound {u w c z : ℝ} (hc : -1 ≤ c) (hc' : c ≤ 0) (hz : 0 ≤ z)
    (hz' : z ≤ 9) (hu : 7/15 ≤ u) (hw : 0 ≤ w) (hw' : w ≤ 1) (hg : w-u ≤ 1/4)
    (hl : loss (c + 7/20*u*z) ≤ 1) :
    1/2-loss (c + 7/20*u*z) ≤ gain u w z (exp (c+2/5)-1) := by
  let s := 7/20*w*z
  let t := s - 2/5
  let h := 7/20*(w-u)*z
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ 63/20 := by
    unfold s
    linarith only [hz', mul_le_mul_of_nonneg_right hw' hz]
  have hh : h ≤ 1 := by
    unfold h
    linarith only [hz', mul_le_mul_of_nonneg_right hg hz]
  have he := bracket_le (x := c+2/5) (t := t) (by linarith only [hc']) hh
    (by unfold t; linarith only [hc,hs]) (by
      unfold h t s
      linarith only [hc, mul_nonneg (by linarith only [hu] : 0 ≤ u) hz])
  rw [show c+2/5+t-h = c+7/20*u*z by unfold t h s; ring] at he
  have hb := nonneg_of_mul_nonneg_right (le_trans
    (by linarith only [hl] : 0 ≤ 1-loss (c+7/20*u*z)) he) (exp_pos t)
  have ht : exp t ≤ 670321/1000000 * major s := by
    rw [show t=-(2/5)+s by unfold t; ring,exp_add]
    exact mul_le_mul exp_factor (major_upper hs hs') (exp_pos _).le (by norm_num)
  have := he.trans (mul_le_mul_of_nonneg_right ht hb)
  change _ ≤ 670321/1000000 * major s * bracket t h (exp (c+2/5)-1) - 1/2
  linarith only [this]

end
end Solution.Field.Stein
