import Solution.Field.Band

/-!
# A tangent for the corner that remains

On each band a supporting line bounds half of the loss from below
and the correction from above. For the former use a lower Taylor
polynomial with a line for every term of degree at least three.
-/

namespace Solution.Field
open Real
noncomputable section

private def slopeP (t : ℝ) := t^2 + t^3/2 + t^4/6 + t^5/24 + t^6/120
private def offsetP (t : ℝ) :=
  2/3*t^3 + 3/8*t^4 + 2/15*t^5 + 5/144*t^6 + 1/140*t^7

private lemma tangent_poly {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    x^2/2 + slopeP t*x - offsetP t ≤ loss x := by
  have h (k : ℕ) : (k:ℝ)*t^(k-1)*x-((k:ℝ)-1)*t^k ≤ x^k := by
    cases k with
    | zero => norm_num
    | succ k =>
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hn : 0 ≤ (x-t)*(x^(k+1)-t^(k+1)) := by
          rcases le_total x t with he|he
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he)
              (sub_nonpos.mpr (pow_le_pow_left₀ hx he _))
          exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (pow_le_pow_left₀ ht he _))
        simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ] at ih hn ⊢
        linarith only [hn,mul_le_mul_of_nonneg_left ih ht]
  apply le_trans _ (lossP_le 2 _)
  norm_num [slopeP,offsetP,lossP,expP,term,Nat.factorial]
  have h₃ := h 3
  have h₄ := h 4
  have h₅ := h 5
  have h₆ := h 6
  have h₇ := h 7
  norm_num at h₃ h₄ h₅ h₆ h₇
  linarith only [h₃,h₄,h₅,h₆,h₇]

private lemma tangent_core (j : Band) (i : Side) {t w : ℝ} (ht : 0 ≤ t)
    (hc : 0 ≤ offsetP t)
    (hw : 0 < 2*j.rates.b*w-j.rates.a)
    (hv : (slopeP t/2-i.slope)^2 + offsetP t/2 +
      (j.rates.b*w^2 + i.slope^2/(4*(2*j.rates.b*w-j.rates.a))) ≤
      1/2-j.intercept i) (x v : ℝ) :
    j.intercept i + i.slope*(x-v) + j.fee v ≤ (loss x+1)/2 := by
  have h₁ : i.slope*x - ((slopeP t/2-i.slope)^2 + offsetP t/2) ≤ loss x/2 := by
    rcases le_total 0 x with hx|hx
    · linarith only [tangent_poly ht hx,sq_nonneg (x/2+slopeP t/2-i.slope)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos i.bounds.1 hx,hc,loss_nonneg x,
      sq_nonneg (slopeP t/2-i.slope)]
  have h₂ : j.fee v - i.slope*v ≤
      j.rates.b*w^2 + i.slope^2/(4*(2*j.rates.b*w-j.rates.a)) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (mul_pos (by norm_num) hw),Band.fee,bonus]
    linarith only [sq_nonneg (2*(2*j.rates.b*w-j.rates.a)*v+i.slope),
      mul_nonneg (mul_nonneg j.pos.1.le hw.le) (sq_nonneg (v^2-w))]
  linarith only [h₁,h₂,hv]


set_option maxHeartbeats 1500000 in
lemma Band.tangent (j : Band) (i : Side) (x v : ℝ) :
    j.intercept i + i.slope*(x-v) + j.fee v ≤ (loss x+1)/2 := by
  cases i
  · rw [intercept,Side.slope]
    linarith only [j.quad v,loss_nonneg x]
  · cases j
    · apply tangent_core .slim .first (t := 26171/100000) (w := 5913/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .light .first (t := 26171/100000) (w := 14441/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .mid .first (t := 26171/100000) (w := 22471/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .upper .first (t := 26171/100000) (w := 1012/3125) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .heavy .first (t := 26171/100000) (w := 47581/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .large .first (t := 26171/100000) (w := 4279/6250) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .last .first (t := 26171/100000) (w := 92867/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
  · cases j
    · apply tangent_core .slim .second (t := 44747/100000) (w := 4059/50000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .light .second (t := 44747/100000) (w := 9407/50000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .mid .second (t := 44747/100000) (w := 7157/25000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .upper .second (t := 44747/100000) (w := 40661/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .heavy .second (t := 44747/100000) (w := 58739/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .large .second (t := 44747/100000) (w := 20887/25000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .last .second (t := 44747/100000) (w := 7091/6250) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
  · cases j
    · apply tangent_core .slim .third (t := 62247/100000) (w := 10469/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .light .third (t := 62247/100000) (w := 23539/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .mid .third (t := 62247/100000) (w := 35329/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .upper .third (t := 62247/100000) (w := 49717/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .heavy .third (t := 62247/100000) (w := 17757/25000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .large .third (t := 62247/100000) (w := 100241/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .last .third (t := 62247/100000) (w := 136231/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
  · cases j
    · apply tangent_core .slim .fourth (t := 77443/100000) (w := 3197/25000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .light .fourth (t := 77443/100000) (w := 28229/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .mid .fourth (t := 77443/100000) (w := 21001/50000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .upper .fourth (t := 77443/100000) (w := 58759/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .heavy .fourth (t := 77443/100000) (w := 41669/50000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .large .fourth (t := 77443/100000) (w := 117007/100000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]
    · apply tangent_core .last .fourth (t := 77443/100000) (w := 1591/1000) <;>
        norm_num [rates,intercept,Side.slope,slopeP,offsetP]

end
end Solution.Field
