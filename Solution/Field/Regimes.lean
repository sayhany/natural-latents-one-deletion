import Solution.Field.LinearForm

/-!
# The two ceilings for the paired loss

One missing corner leads to the maximum of five lines. Two missing
corners give a constant ceiling. If the loss itself is smaller than
both, use the growing curvature of the loss for an extra saving.
-/

namespace Solution.Field
open Real
noncomputable section

inductive Regime
  | plain
  | low
  | part (j : Band)
  | wide

def roof : Regime → ℝ → ℝ
  | .part j, _ => 1-j.maximum
  | .wide, r => 1/2 - 39/100*curvature r
  | _, _ => 1/2

def line : Regime → Side → ℝ → ℝ → ℝ
  | .part j, i, r, s => j.support i r s
  | j, _, r, _ => roof j r

def envelope (j : Regime) (r s : ℝ) :=
  max (line j .flat r s) (max (line j .first r s) (max (line j .second r s)
    (max (line j .third r s) (line j .fourth r s))))

lemma line_le (j : Regime) (i : Side) (r s : ℝ) : line j i r s ≤ envelope j r s := by
  cases i <;> simp [envelope,le_max_iff]

lemma envelope_le (j : Regime) {r s y : ℝ} (h : ∀ i, line j i r s ≤ y) :
    envelope j r s ≤ y := by
  simp only [envelope,max_le_iff]
  exact ⟨h _,h _,h _,h _,h _⟩

lemma envelope_at (j : Regime) (r s : ℝ) : ∃ i, envelope j r s = line j i r s := by
  by_contra! h
  have he (i : Side) : line j i r s < envelope j r s :=
    lt_of_le_of_ne (line_le j i r s) (Ne.symm (h i))
  have hh : envelope j r s < envelope j r s := by
    conv => lhs; unfold envelope
    simp only [max_lt_iff]
    exact ⟨he _,he _,he _,he _,he _⟩
  exact lt_irrefl _ hh

def ceiling (j : Regime) (r s : ℝ) := min (roof j r) (envelope j r s)

def charge : Regime → ℝ → ℝ
  | .part j, _ => j.gain
  | .wide, r => 13/100 * curvature r
  | _, _ => 0

def penalty : Regime → ℝ → ℝ → ℝ
  | .part j, r, t => j.penalty r t
  | _, _, _ => 0

lemma penalty_nn (j : Regime) (r t : ℝ) : 0 ≤ penalty j r t := by
  cases j
  all_goals first | exact le_rfl | exact Band.penalty_nn _ _ _

def Applies : Regime → ℝ → ℝ → Prop
  | .plain, u, _ => u ≤ 3/4
  | .low, u, c => 3/4 ≤ u ∧ c ≤ -(63/100)
  | _, u, c => 3/4 ≤ u ∧ -(63/100) ≤ c

def capLoss (j : Regime) (u c s : ℝ) :=
  if loss (c+s) ≤ ceiling j (tilt c) s
    then loss (c+s) - penalty j (tilt c) (min s (7/20*u))
    else ceiling j (tilt c) s

def base : Regime → ℝ → ℝ → ℝ → ℝ
  | .plain, _, c, s => curve c s
  | .low, _, c, s => curve c s
  | .part j, u, c, s => capLoss (.part j) u (min c 0) s
  | .wide, u, c, s => capLoss .wide u (min c 0) s

lemma capLoss_le (j : Regime) (u c s : ℝ) : capLoss j u c s ≤ loss (c+s) := by
  unfold capLoss
  split
  · exact sub_le_self _ (penalty_nn _ _ _)
  next h => exact (not_le.mp h).le

lemma capLoss_le_ceiling (j : Regime) (u c s : ℝ) : capLoss j u c s ≤ ceiling j (tilt c) s := by
  unfold capLoss
  split
  next h => exact (sub_le_self _ (penalty_nn _ _ _)).trans h
  exact le_rfl

lemma upper_center {z : ℝ} (h : -1 ≤ z) (h' : z ≤ 3/5) : loss z ≤ 3/10 := by
  rcases le_total z 0 with hz|hz
  · apply le_trans (loss_decreasing hz h)
    have he : 7/20 ≤ (exp 1)⁻¹ := by
      rw [← one_div,le_div_iff₀ (exp_pos _)]
      linarith only [exp_one_lt_d9]
    rw [loss,exp_neg]
    linarith only [he]
  apply le_trans (loss_increasing hz h')
  have he := expP_le_of_pos 2 (by norm_num : (0:ℝ) ≤ 3/5)
  norm_num [expP,term,Nat.factorial] at he
  rw [loss]
  linarith only [he]

lemma band_floor (j : Band) (r s : ℝ) : 3/10 ≤ ceiling (.part j) r s := by
  refine le_min (by rw [roof]; linarith only [j.max_bounds.2])
    (le_trans ?_ (line_le _ .flat _ _))
  rw [line,Band.support,Band.intercept,Side.slope]
  linarith only [j.max_bounds.2]

lemma wide_fee {r : ℝ} (hr : -(21/100) ≤ r) (v : ℝ) :
    wideBonus r v ≤ 39/100*curvature r := by
  unfold wideBonus bonus
  linarith only [mul_nonneg (curvature_nn hr) (sq_nonneg (v^2-39/50))]

lemma wide_shift {r t : ℝ} (hr : -(21/100) ≤ r) (ht : t^2 ≤ 1) (v : ℝ) :
    wideBonus r (t*v) ≤ curvature r*v^2 := by
  unfold wideBonus bonus
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (sq_nonneg v))
    (curvature_nn hr),mul_nonneg (curvature_nn hr) (show 0 ≤ (t*v)^4 by positivity)]

end
end Solution.Field
