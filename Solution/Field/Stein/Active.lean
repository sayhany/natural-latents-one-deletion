import Solution.Field.Stein.Domains
import Solution.Field.Stein.Scalar

/-!
# Two central intervals

The first transition is where the loss hits the lower of the two
ceilings. Beyond the small central interval, the derivative of the
loss exceeds every slope in the envelope. The second transition
occurs when the envelope reaches the constant ceiling.
-/

namespace Solution.Field.Stein
open stoch_to_det Signals Finset Real
noncomputable section

variable {u c : ℝ} {j : Regime}

def Active (j : Regime) (u c y : ℝ) :=
  loss (c+7/20*u*y^2) ≤ ceiling j (tilt c) (7/20*u*y^2)

def Below (j : Regime) (u c y : ℝ) :=
  7/20*u*y^2 ≤ 3/5 ∨ envelope j (tilt c) (7/20*u*y^2) < roof j (tilt c)

structure Central (P : ℝ → Prop) (b : ℤ) : Prop where
  back : ∀ {x y : ℝ}, x^2 ≤ y^2 → P y → P x
  center : ∀ {y : ℝ}, y^2 ≤ 1 → P y
  width : ∀ {y : ℝ}, P y → 10*y^2 < b

lemma line_step (j : Regime) (i : Side) (r : ℝ) {s t : ℝ} (h : s ≤ t) :
    line j i r s ≤ line j i r t ∧ line j i r t ≤ line j i r s + 21/25*(t-s) := by
  cases j with
  | plain | low | wide => constructor <;> simp only [line] <;> linarith only [h]
  | part b =>
    simp only [line,Band.support]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right i.bounds.1 (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right i.bounds.2 (sub_nonneg.mpr h)]

lemma ceiling_step (j : Regime) (r : ℝ) {s t : ℝ} (h : s ≤ t) :
    ceiling j r t ≤ ceiling j r s + 21/25*(t-s) := by
  rw [ceiling,ceiling]
  rcases le_total (roof j r) (envelope j r s) with he|he
  · rw [min_eq_left he]
    exact (min_le_left _ _).trans (by linarith only [h])
  rw [min_eq_right he]
  apply (min_le_right _ _).trans
  apply envelope_le
  intro i
  exact (line_step j i r h).2.trans (add_le_add_left (line_le _ _ _ _) _)

lemma active_back (hc : Valid j u c) {x y : ℝ} (h : x^2 ≤ y^2)
    (ha : Active j u c y) : Active j u c x := by
  let s := 7/20*u*x^2
  let t := 7/20*u*y^2
  have hu := hc.nonneg
  have hst : s ≤ t := mul_le_mul_of_nonneg_left h (by positivity)
  change loss (c+t) ≤ ceiling j (tilt c) t at ha
  change loss (c+s) ≤ ceiling j (tilt c) s
  rcases le_total (c+s) (3/5) with hl|hl
  · exact hc.minor (by unfold s; positivity) hl
  have hi : 21/25 ≤ exp (c+s)*(c+s) := by
    apply le_trans _ (slope_mono (by norm_num : (-1:ℝ) ≤ 3/5) hl)
    linarith only [add_one_le_exp (3/5)]
  have h₁ : -1 ≤ c+s := by linarith only [hl]
  have h₂ : -1 ≤ c+t := by linarith only [hl,hst]
  linarith only [ha,ceiling_step j (tilt c) hst,supporting h₁ h₂,
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hst)]

lemma active_loss (hc : Valid j u c) {y : ℝ} (ha : Active j u c y) :
    loss (c+7/20*u*y^2) ≤ 1 := ha.trans ((min_le_left _ _).trans (hc.bounds 0).2)

lemma active_small (hc : Valid j u c) {y : ℝ} (ha : Active j u c y) :
    10*y^2 < height j := by
  have hh : c+7/20*u*y^2 ≤ 1 := by
    have he := active_loss hc ha
    rw [loss] at he
    by_contra! h
    linarith only [he,mul_pos (sub_pos.mpr h) (exp_pos (c+7/20*u*y^2))]
  have he := hc.applies
  by_contra! h
  have hu := hc.nonneg
  cases j
  · norm_num [height] at h
    linarith only [mul_le_mul_of_nonneg_left h hu,hc.bot,hh,hc.free]
  · norm_num [height] at h
    have hv := (show 3/4 ≤ u ∧ c ≤ -(63/100) from he).1
    have hx : 9/10 ≤ c+7/20*u*y^2 := by
      linarith only [mul_le_mul_of_nonneg_left h hu,hc.bot,hv]
    have hm := loss_increasing (by norm_num : (0:ℝ) ≤ 9/10) hx
    have ht : 1/2 < loss (9/10) := by
      apply lt_of_lt_of_le _ (lossP_le 1 _)
      norm_num [lossP,expP,term,Nat.factorial]
    have hl := ha.trans (min_le_left _ _)
    simp only [roof] at hl
    exact (not_lt.mpr (hm.trans hl)) ht
  all_goals
    norm_num [height] at h
    have hv : 3/4 ≤ u ∧ -(63/100) ≤ c := he
    linarith only [mul_le_mul_of_nonneg_left h hu,hh,hv.1,hv.2]

lemma active_central (hc : Valid j u c) : Central (Active j u c) (height j) := by
  refine ⟨fun hx ha => active_back hc hx ha,?_,fun ha => active_small hc ha⟩
  intro y hy
  have hu := hc.nonneg
  exact hc.minor (by positivity) (by
    linarith only [hc.top,hc.unit,mul_le_mul_of_nonneg_left hy hu])

lemma below_central (hc : Valid j u c) : Central (Below j u c) (cuts j).edge := by
  have hu := hc.nonneg
  constructor
  · intro x y h ha
    have he := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 7/20*u)
    rcases ha with hl|hr
    · exact Or.inl (he.trans hl)
    right
    exact lt_of_le_of_lt (envelope_le _ (fun i =>
      (line_step _ i _ he).1.trans (line_le _ _ _ _))) hr
  · intro y hy
    exact Or.inl (by linarith only [hc.unit,mul_le_mul_of_nonneg_left hy hu])
  intro y ha
  by_contra! h
  have hh : (63:ℝ) ≤ (cuts j).edge := by
    exact_mod_cast (height_limits j).1.trans (height_limits j).2.2
  have ht : ¬7/20*u*y^2 ≤ 3/5 := by
    linarith only [mul_le_mul_of_nonneg_left (hh.trans h) hu,hc.free]
  exact (ha.resolve_left ht).not_ge (hc.far h)

end
end Solution.Field.Stein
