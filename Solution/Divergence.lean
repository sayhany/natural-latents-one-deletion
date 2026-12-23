import stoch_to_det.NVarCoordinates
import stoch_to_det.Toolkit
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Divergence for finite distributions

Both the spin estimates and the entropy inequality for contacts
use natural logarithms. The linear correction in δ gives a
nonnegative divergence for unnormalized masses under absolute
continuity.
-/

namespace Solution.Divergence
open stoch_to_det Finset Real
noncomputable section

def δ (a b : ℝ) := a * (log a - log b) - a + b

variable {a b : ℝ}

lemma scalar_var (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (t : ℝ) :
    a * t ≤ δ a b + b * (exp t - 1) := by
  unfold δ
  by_cases hz : a = 0
  · rw [hz]
    linarith only [mul_nonneg hb (exp_pos t).le]
  have hb' := mt hab hz
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (t + log b - log a)) ha
  rw [exp_sub, exp_add, exp_log (hb.lt_of_ne (Ne.symm hb')), exp_log (ha.lt_of_ne (Ne.symm hz)),
    mul_div_cancel₀ _ hz] at h
  linarith

lemma δ_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    0 ≤ δ a b := by simpa using scalar_var ha hb hab 0

variable {Ω : Type} [Fintype Ω] {p q : Ω → ℝ}

lemma one (hp : IsPMF p) : ∑ x, p x = 1 := hp.total

def divg (p q : Ω → ℝ) := ∑ x, p x * (log (p x) - log (q x))

lemma sum_δ (hp : IsPMF p) (hq : IsPMF q) : ∑ x, δ (p x) (q x) = divg p q := by
  simp only [δ, sum_add_distrib, sum_sub_distrib, one hp, one hq, sub_add_cancel, divg]

lemma divg_nonneg (hp : IsPMF p) (hq : IsPMF q) (h : AbsCont p q) :
    0 ≤ divg p q := by
  rw [← sum_δ hp hq]
  exact sum_nonneg fun x _ => δ_nonneg (hp.nonneg x) (hq.nonneg x) (h x)

lemma entropy_log (hp : IsPMF p) : (log 2) * H p = -(∑ x, p x * log (p x)) := by
  have h : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  simp only [H, hp.total, lg_eq_log_div, one_div, Real.log_inv, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by field_simp

lemma divg_entropy (hp : IsPMF p) :
    divg p q = -(log 2) * H p - ∑ x, p x * log (q x) := by
  rw [neg_mul, entropy_log hp, neg_neg, ← sum_sub_distrib]
  simp only [divg, mul_sub]

end
end Solution.Divergence
