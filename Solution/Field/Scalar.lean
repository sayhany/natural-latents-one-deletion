import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Solution.Hard
import Solution.Divergence

/-!
# Elementary estimates for an exponential family of spins

The log normalizer has derivative tanh, with second derivative between
zero and one. Both the divergence of two tilted products and the
log odds of a missing coordinate can therefore be estimated uniformly.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

lemma mono_pos {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (h : ∀ x, 0 ≤ x → 0 ≤ g x) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : f x ≤ f y := by
  rcases hy.eq_or_lt with rfl|hxy
  · exact le_rfl
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g hxy hc.continuousOn (fun z _ => hd z)
  have ht := h z (hx.trans hz.1.le)
  rw [he] at ht
  have hd := (le_div_iff₀ (sub_pos.mpr hxy)).mp ht
  linarith only [hd]

lemma tangent {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (h : Monotone g) (x y : ℝ) : f x + (y-x) * g x ≤ f y := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  rcases lt_trichotomy x y with hl|rfl|hr
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g hl hc.continuousOn (fun z _ => hd z)
    have he' := (div_eq_iff (sub_pos.mpr hl).ne').mp he.symm
    linarith only [he', mul_le_mul_of_nonneg_left (h hz.1.le) (sub_pos.mpr hl).le]
  · simp
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g hr hc.continuousOn (fun z _ => hd z)
    have he' := (div_eq_iff (sub_pos.mpr hr).ne').mp he.symm
    linarith only [he', mul_le_mul_of_nonneg_left (h hz.2.le) (sub_pos.mpr hr).le]

lemma dtanh (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  simp_rw [show tanh = (fun z => sinh z / cosh z) by ext; exact tanh_eq_sinh_div_cosh _]
  have h := (hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq] at h
  exact h

lemma dlogcosh (x : ℝ) : HasDerivAt (fun z => log (cosh z)) (tanh x) x := by
  rw [tanh_eq_sinh_div_cosh]
  exact (hasDerivAt_cosh x).log (cosh_pos _).ne'

lemma dtail (x : ℝ) :
    HasDerivAt (fun z => z^2/2 - log (cosh z)) (x - tanh x) x := by
  have h := (((hasDerivAt_id' x).pow 2).div_const 2).sub (dlogcosh x)
  rw [show (↑(2:ℕ) : ℝ) * x ^ (2-1:ℕ) * 1 / 2 = x by norm_num] at h
  exact h

lemma mono_tail : Monotone (fun x : ℝ => x - tanh x) := by
  apply monotone_of_hasDerivAt_nonneg (fun x => (hasDerivAt_id' x).sub (dtanh x))
  intro x
  change 0 ≤ 1 - 1 / cosh x ^ 2
  exact sub_nonneg.mpr ((div_le_one (pow_pos (cosh_pos x) 2)).mpr
    (one_le_pow₀ (one_le_cosh x)))

lemma upper_logcosh (s t : ℝ) :
    log (cosh t) - log (cosh s) - (t-s) * tanh s ≤ (t-s)^2 / 2 := by
  linarith only [tangent dtail mono_tail s t]

lemma logcosh_diff (s t : ℝ) :
    |log (cosh t) - log (cosh s)| ≤ |t^2 - s^2| / 2 := by
  have h (x y : ℝ) (hxy : |x| ≤ |y|) :
      0 ≤ log (cosh y) - log (cosh x) ∧
        log (cosh y) - log (cosh x) ≤ (y^2 - x^2) / 2 := by
    have ha := mono_pos dtail (fun x hx => by simpa using mono_tail hx) (abs_nonneg x) hxy
    have hb := mono_pos dlogcosh (fun x hx => by
      simpa using monotone_of_hasDerivAt_nonneg dtanh
        (show 0 ≤ fun y => 1 / cosh y ^ 2 from fun y => div_nonneg zero_le_one (sq_nonneg _)) hx)
      (abs_nonneg x) hxy
    simp only [sq_abs, cosh_abs] at ha hb
    constructor <;> linarith only [ha, hb]
  rcases le_total |s| |t| with h₀|h₀
  · rw [abs_of_nonneg (h s t h₀).1]
    linarith only [(h s t h₀).2, le_abs_self (t^2-s^2)]
  · rw [abs_sub_comm, abs_of_nonneg (h t s h₀).1]
    linarith only [(h t s h₀).2, neg_le_abs (t^2-s^2)]

lemma logcosh_approx (x : ℝ) :
    |log (cosh x) - x^2/2| ≤ x^4 / 4 := by
  have hx : 1 + x^2/2 ≤ cosh x := by
    have he := Real.cosh_two_mul (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cosh_sq] at he
    have ht : (x/2)^2 ≤ sinh (x/2) ^ 2 := by
      rw [sq_le_sq, abs_sinh]
      exact self_le_sinh_iff.mpr (abs_nonneg _)
    linarith only [ht, he]
  have h₀ : 0 < 1 + x^2/2 := by positivity
  have he : (1+x^2/2)⁻¹ ≤ 1 - x^2/2 + x^4/4 := by
    rw [inv_le_iff_one_le_mul₀ h₀]
    linarith only [show 0 ≤ x^6 by positivity]
  rw [abs_of_nonpos (sub_nonpos.mpr ((log_le_iff_le_exp (cosh_pos _)).mpr
    (cosh_le_exp_half_sq _)))]
  linarith only [he, one_sub_inv_le_log_of_pos h₀, log_le_log h₀ hx]

def totalSpin {n : ℕ} (x : Cube n) := ∑ i, spin (x i)

lemma spin_sq (b : Bit) : spin b ^ 2 = 1 := by unfold spin; split <;> norm_num

lemma abs_spin (b : Bit) : |spin b| = 1 := by unfold spin; split <;> norm_num

lemma spin_bound {n : ℕ} (x : Cube n) : |totalSpin x| ≤ n := by
  refine (abs_sum_le_sum_abs (fun i => spin (x i)) univ).trans_eq ?_
  simp [abs_spin]

lemma coin_avg (s : ℝ) : coin s 0 - coin s 1 = tanh s := by
  simp only [coin, spin, if_true, one_ne_zero, if_false, mul_one, mul_neg, ← sub_div,
    tanh_eq_sinh_div_cosh, sinh_eq]
  ring

lemma branch_pos {n : ℕ} (s : ℝ) (x : Cube n) : 0 < branch n s x :=
  prod_pos (s := univ) fun i _ => coin_pos s (x i)

lemma branch_spin (n : ℕ) (s : ℝ) :
    ∑ x, branch n s x * totalSpin x = n * tanh s := by
  have he (i : Fin n) : (∑ x, branch n s x * spin (x i)) = tanh s := by
    change (∑ x, branch n s x * spin (coordinateView i x)) = _
    rw [← sum_push_mul, Fin.sum_univ_two]
    change marg (branch n s) i 0 * spin 0 + marg (branch n s) i 1 * spin 1 = _
    have h : marg (branch n s) i = coin s := marg_tensor (fun _ => coin_pmf s) i
    rw [h, ← coin_avg]
    simp [spin, sub_eq_add_neg]
  simp only [totalSpin, mul_sum]
  rw [sum_comm]
  simp [he]

lemma log_branch {n : ℕ} (s : ℝ) (x : Cube n) :
    log (branch n s x) = s * totalSpin x - n * (log 2 + log (cosh s)) := by
  rw [branch_exp, log_mul (base_pos n s).ne' (exp_pos _).ne', log_exp,
    base, log_inv, log_pow, log_mul (by norm_num) (cosh_pos s).ne', totalSpin]
  ring

lemma branch_divg (n : ℕ) (s t : ℝ) :
    Divergence.divg (branch n s) (branch n t) ≤ n * (t-s)^2 / 2 := by
  have he (x : Cube n) : branch n s x * (log (branch n s x) - log (branch n t x)) =
      branch n s x * (n * (log (cosh t) - log (cosh s))) -
      (t-s) * (branch n s x * totalSpin x) := by
    rw [log_branch, log_branch]
    ring
  simp only [Divergence.divg, he, sum_sub_distrib, ← sum_mul, ← mul_sum, mass_one (branch_pmf n s),
    branch_spin]
  linarith only [mul_le_mul_of_nonneg_left (upper_logcosh s t) (Nat.cast_nonneg (α := ℝ) n)]

end
end Solution.Field
