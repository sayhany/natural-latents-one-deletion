import Solution.Field.Fair
import Solution.Field.Tilt

/-!
# The antisymmetric part on a subcube

The term removed by reflection is a linear form in the free signs.
Its second and fourth moments will provide a correction to the
paired cost. These estimates hold even if all coefficients vanish.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n : ℕ}

def form (a : Fin n → ℝ) (S : Finset (Fin n)) (x : Cube n) :=
  ∑ i ∈ S, a i * spin (x i)

def energy (a : Fin n → ℝ) (S : Finset (Fin n)) := ∑ i ∈ S, (a i)^2

lemma form_reverse (a : Fin n → ℝ) (S : Finset (Fin n)) (x : Cube n) :
    form a S (reversed x) = -form a S x := by
  simp only [form,reversed,spin_opposite,mul_neg,sum_neg_distrib]

lemma form_step {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (a : Fin n → ℝ) (f : ℝ → ℝ) :
    2 * (∑ x, fair n x * f (form a (insert i S) x)) =
      ∑ x, fair n x * (f (a i + form a S x) + f (-a i + form a S x)) := by
  rw [← pair_average i]
  apply sum_congr rfl
  intro x _
  have hv : form a S (turn i x) = form a S x := by
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [turn,hji]
  have he (y : Cube n) : form a (insert i S) y = a i * spin (y i) + form a S y :=
    by unfold form; rw [sum_insert hi]
  rw [he,he,hv,show fair n (turn i x) = fair n x from rfl,
    show spin (turn i x i) = -spin (x i) by rw [turn,Function.update_self,spin_opposite]]
  unfold spin
  split
  · simp [mul_add]
  · simp [mul_add,add_comm]

lemma form_second (a : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ x, fair n x * (form a S x)^2 = energy a S := by
  induction S using Finset.induction_on with
  | empty => simp [energy,form]
  | @insert i S hi ih =>
    have he := form_step hi a (fun t => t^2)
    simp only [show ∀ b t : ℝ, (b+t)^2+(-b+t)^2=2*(b^2+t^2) by intros; ring,
      mul_left_comm (fair n _) 2,← mul_sum,mul_add,sum_add_distrib,← sum_mul,
      mass_one (fair_pmf n),one_mul,ih] at he
    rw [energy,sum_insert hi]
    unfold energy at he
    linarith only [he]

lemma form_fourth (a : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ x, fair n x * (form a S x)^4 ≤ 3 * (energy a S)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [energy,form]
  | @insert i S hi ih =>
    have he := form_step hi a (fun t => t^4)
    simp only [show ∀ b t : ℝ, (b+t)^4+(-b+t)^4=2*(b^4+(6*b^2)*t^2+t^4)
      by intros; ring, mul_left_comm (fair n _) 2,← mul_sum,mul_add,sum_add_distrib,← sum_mul,
      mass_one (fair_pmf n),one_mul,mul_left_comm (fair n _) (6*(a i)^2),
      form_second] at he
    rw [energy,sum_insert hi]
    unfold energy at he ih
    linarith only [he,ih,show 0 ≤ (a i)^4 by positivity]

lemma bonus_bound (a : Fin n → ℝ) (S : Finset (Fin n)) {b : ℝ} (q : ℝ) (hb : 0 ≤ b) (t : ℝ) :
    q * (t^2 * energy a S) - 3*b * (t^2 * energy a S)^2 ≤
      ∑ x, fair n x * bonus q b (t * form a S x) := by
  simp only [bonus, mul_pow, mul_sub, sum_sub_distrib, ← mul_assoc (q) (t^2),
    ← mul_assoc b (t^4), mul_left_comm (fair n _) (q*t^2), mul_left_comm (fair n _) (b*t^4),
    ← mul_sum,form_second]
  linarith only [mul_le_mul_of_nonneg_left (form_fourth a S) (show 0 ≤ b*t^4 by positivity)]

lemma fee_mean (j : Band) {a : Fin n → ℝ} {S : Finset (Fin n)}
    (hl : j.rates.lo ≤ energy a S) (hu : energy a S ≤ j.rates.hi) :
    j.gain ≤ ∑ x, fair n x * j.fee (form a S x) := by
  have ht := bonus_bound a S j.rates.a j.pos.1.le 1
  simp only [one_mul,one_pow] at ht
  apply le_trans _ ht
  have hh := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  cases j <;> simp only [Band.rates,Band.gain] at hh ⊢ <;> linarith only [hh]

def wideBonus (r v : ℝ) := bonus (curvature r) (curvature r / (39/25)) v

lemma wide_mean {a : Fin n → ℝ} {S : Finset (Fin n)} (h : 13/50 ≤ energy a S)
    {r : ℝ} (hr : -(21/100) ≤ r) :
    ∃ t : ℝ, t^2 ≤ 1 ∧ 13/100 * curvature r ≤
      ∑ x, fair n x * wideBonus r (t * form a S x) := by
  have hp : 0 < energy a S := by linarith only [h]
  let t := √(13/50 / energy a S)
  have ht : t^2 = 13/50 / energy a S := sq_sqrt (by positivity)
  have hb : 0 ≤ curvature r / (39/25) := div_nonneg (curvature_nn hr) (by norm_num)
  refine ⟨t,ht.le.trans ((div_le_one hp).mpr h),le_trans ?_
    (bonus_bound a S (curvature r) hb t)⟩
  rw [show t^2 * energy a S = 13/50 by rw [ht,div_mul_cancel₀ _ hp.ne']]
  exact le_of_eq (by ring)

end
end Solution.Field
