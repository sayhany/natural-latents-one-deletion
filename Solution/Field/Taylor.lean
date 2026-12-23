import Solution.Field.Scalar

/-!
# Taylor lower bound for the loss

Integration of signed Taylor errors give a lower bound for the
divergence integrand on the entire real line.
-/

namespace Solution.Field
open Finset Real
noncomputable section

lemma from_zero {f g : ℝ → ℝ} (hf : f 0 = 0) (hd : ∀ x, HasDerivAt f (g x) x)
    (h : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf ▸ mono_pos hd h le_rfl hx

lemma log_ratio {a b : ℝ} (hb : 0 < b) (hle : b ≤ a) :
    (a+b) * log (b/a) ≤ 2 * (b-a) := by
  have ha := hb.trans_le hle
  let z := log (b/a) / 2
  have hz : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (log_nonpos (by positivity) ((div_le_one ha).mpr hle)) zero_le_two
  have hh : z ≤ tanh z := by simpa using mono_tail hz
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos z), sinh_eq, cosh_eq] at hh
  have hp := mul_le_mul_of_nonneg_right hh (show 0 ≤ exp z * a by positivity)
  have he : exp z * exp z * a = b := by
    rw [← exp_add, show z+z = log (b/a) by unfold z; ring, exp_log (by positivity),
      div_mul_cancel₀ _ ha.ne']
  have hi : exp (-z) * exp z * a = a := by rw [← exp_add]; simp
  have hu : (a+b) * (2*z) ≤ 2 * (b-a) := by
    linarith only [hp, he, hi, congrArg (z * ·) he, congrArg (z * ·) hi]
  unfold z at hu
  linarith only [hu]

def term (k : ℕ) (x : ℝ) := x ^ k / (k.factorial : ℝ)

lemma dterm (k : ℕ) (x : ℝ) : HasDerivAt (term (k+1)) (term k x) x := by
  have h := ((hasDerivAt_id' x).pow (k+1)).div_const ((k+1).factorial : ℝ)
  convert h using 1 <;> try rfl
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_one, term]
  have hn : (↑(k+1) : ℝ) ≠ 0 := by positivity
  field_simp

def expP : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, x => expP k x + term (k+1) x

lemma dexpP (k : ℕ) (x : ℝ) : HasDerivAt (expP (k+1)) (expP k x) x := by
  induction k with
  | zero =>
    have h := (hasDerivAt_const x (1:ℝ)).add (dterm 0 x)
    convert h using 1 <;> try rfl
    simp [expP, term]
  | succ k ih => exact ih.add (dterm (k+1) x)

@[simp] lemma expP_zero (k : ℕ) : expP k 0 = 1 := by
  induction k <;> simp [expP, term, *]

lemma expP_sign (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^k * (expP k (-x) - exp (-x)) := by
  induction k generalizing x with
  | zero => simpa [expP] using sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  | succ k ih =>
    exact from_zero (f := fun z => (-1:ℝ)^(k+1) * (expP (k+1) (-z) - exp (-z))) (by simp)
      (fun z => (((dexpP k (-z)).sub (hasDerivAt_exp (-z))).comp z
        (hasDerivAt_id' z).neg).const_mul _)
      (fun z hz => by rw [pow_succ]; linarith only [ih hz]) hx

lemma expP_le_of_pos (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : expP k x ≤ exp x := by
  induction k generalizing x with
  | zero => exact one_le_exp_iff.mpr hx
  | succ k ih =>
    exact sub_nonneg.mp (from_zero (f := fun z => exp z - expP (k+1) z) (by simp)
      (fun z => (hasDerivAt_exp z).sub (dexpP k z)) (fun _ hz => sub_nonneg.mpr (ih hz)) hx)

lemma expP_le (k : ℕ) (x : ℝ) : expP (2*k+1) x ≤ exp x := by
  rcases le_total 0 x with h|h
  · exact expP_le_of_pos _ h
  have ht := expP_sign (2*k+1) (neg_nonneg.mpr h)
  rw [neg_neg, pow_succ, pow_mul] at ht
  norm_num at ht
  linarith only [ht]

def lossP (k : ℕ) (x : ℝ) := x * expP (k+1) x - expP (k+2) x + 1

lemma lossP_le (k : ℕ) (x : ℝ) : lossP (2*k+1) x ≤ exp x * x - exp x + 1 := by
  let i := 2*k+1
  let f (x : ℝ) := exp x * x - exp x + 1 - lossP i x
  have hf : f 0 = 0 := by simp [f, lossP]
  have hd (z : ℝ) : HasDerivAt f (z * (exp z - expP i z)) z := by
    have he := ((((hasDerivAt_exp z).mul (hasDerivAt_id' z)).sub (hasDerivAt_exp z)).add_const
      1).sub ((((hasDerivAt_id' z).mul (dexpP i z)).sub (dexpP (i+1) z)).add_const 1)
    convert he using 1 <;> first | rfl | ring
  apply sub_nonneg.mp
  rcases le_total 0 x with h|h
  · exact from_zero hf hd (fun z hz => mul_nonneg hz (sub_nonneg.mpr (expP_le k z))) h
  have hm := from_zero (f := fun z => f (-z)) (by simpa using hf)
    (fun z => (hd (-z)).comp z (hasDerivAt_id' z).neg)
    (fun z hz => by
      simpa using mul_nonneg hz (sub_nonneg.mpr (expP_le k (-z)))) (neg_nonneg.mpr h)
  rwa [neg_neg] at hm

end
end Solution.Field
