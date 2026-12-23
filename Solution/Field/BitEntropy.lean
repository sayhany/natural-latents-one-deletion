import Solution.Field.Flip

/-!
# Binary entropy controls the effect of a resampling

In bits, the entropy of a coin is at least four times the product
of its probabilities. Bound the two log losses separately by a
quadratic touching at one half and at one.
-/

namespace Solution.Field
open stoch_to_det Signals Real Finset
noncomputable section

def entropy (x : ℝ) := -(x * log x + (1-x) * log (1-x))

def correction (t : ℝ) := -log t - (1-t)*(2*log 2 + (4*log 2-4)*(t-1/2))

def factorSign (t : ℝ) := 1 + (4*log 2-4)*t

lemma correction_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt correction ((2*t-1)*factorSign t/t) t := by
  have hd := (hasDerivAt_log ht.ne').neg.sub (((hasDerivAt_id' t).const_sub 1).mul
    ((((hasDerivAt_id' t).sub_const (1/2)).const_mul (4*log 2-4)).const_add (2*log 2)))
  convert hd using 1 <;> try rfl
  unfold factorSign
  field_simp
  ring

lemma correction_step {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃ t, a < t ∧ t < b ∧ (2*t-1)*factorSign t/t = (correction b - correction a)/(b-a) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope correction (fun z => (2*z-1)*factorSign z/z)
    hb (fun z h => (correction_deriv (ha.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun z h => correction_deriv (ha.trans h.1))
  exact ⟨t,ht.1,ht.2,he⟩

lemma factorSign_anti : Antitone factorSign := by
  intro a b h
  unfold factorSign
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_left h (by linarith only [log_two_lt_d9]))

lemma correction_nn {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : 0 ≤ correction x := by
  have h₀ : correction (1/2) = 0 := by rw [correction, one_div, log_inv]; ring
  have h₁ : correction 1 = 0 := by simp [correction]
  rcases lt_trichotomy x (1/2) with h|rfl|h
  · obtain ⟨t,ha,hb,he⟩ := correction_step hx h
    have hp : 0 ≤ factorSign t := (show 0 ≤ factorSign (1/2) by
      unfold factorSign; linarith only [log_two_gt_d9]).trans (factorSign_anti hb.le)
    have hn := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (show 2*t-1 ≤ 0 by linarith) hp) (hx.trans ha).le
    rw [he, div_le_iff₀ (sub_pos.mpr h), zero_mul, h₀] at hn
    linarith only [hn]
  · exact h₀.ge
  rcases le_total 0 (factorSign x) with h'|h'
  · obtain ⟨t,ha,hb,he⟩ := correction_step (by norm_num) h
    have hp := div_nonneg (mul_nonneg (show 0 ≤ 2*t-1 by linarith)
      (h'.trans (factorSign_anti hb.le))) (show 0 ≤ t by linarith)
    rw [he, le_div_iff₀ (sub_pos.mpr h), zero_mul, h₀] at hp
    linarith only [hp]
  rcases hx'.eq_or_lt with rfl|hlt
  · exact h₁.ge
  obtain ⟨t,ha,hb,he⟩ := correction_step hx hlt
  have hn := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2*t-1 by linarith) ((factorSign_anti ha.le).trans h')) (hx.trans ha).le
  rw [he, div_le_iff₀ (sub_pos.mpr hlt), zero_mul, h₁] at hn
  linarith only [hn]

lemma quad_entropy {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    log 2 * (4*x*(1-x)) ≤ entropy x := by
  rcases hx.1.eq_or_lt with h|h
  · simp [← h,entropy]
  rcases hx.2.eq_or_lt with h'|h'
  · simp [h',entropy]
  have h₀ := mul_nonneg h.le (correction_nn h hx.2)
  have h₁ := mul_nonneg (sub_nonneg.mpr hx.2) (correction_nn (sub_pos.mpr h') (by linarith))
  unfold entropy
  unfold correction at *
  linarith only [h₀,h₁]

lemma fiber_entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log 2 * (4*a*b/(a+b)) ≤ a*(log (a+b)-log a) + b*(log (a+b)-log b) := by
  have hc := add_pos ha hb
  have hh : a/(a+b) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hc).mpr (le_add_of_nonneg_right hb.le)⟩
  have he := quad_entropy hh
  unfold entropy at he
  rw [show 1-a/(a+b)=b/(a+b) by field_simp; ring, log_div ha.ne' hc.ne', log_div hb.ne' hc.ne'] at he
  field_simp at he ⊢
  linarith only [he]

end
end Solution.Field
