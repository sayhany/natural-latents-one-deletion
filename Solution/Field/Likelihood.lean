import Solution.Field.Test

/-!
# The likelihood on a deterministic cell

The log density of the visible law is uniformly close to a quadratic.
After restricting to the cell and dividing by its product of marginals,
only the constant and additive terms change on the support.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n m : ℕ} {g : ℝ} {r : Cube n → ℝ}

lemma source_error (hn : 0 < n) (h : 10 * n * m * g^2 = 7)
    (hm : 1000000 * (n:ℝ)^2 ≤ m) (x : Cube n) :
    |log (source n m g x) - (m * log 2 - log (norming n m g) + 7/20 * (n:ℝ)⁻¹ * totalSpin x^2)| ≤
      1/1000000 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by linarith only [hm, sq_pos_of_pos hn']
  have he : 7/20 * (n:ℝ)⁻¹ * totalSpin x ^ 2 = m * ((g * totalSpin x)^2/2) := by
    field_simp
    linarith only [congrArg (fun z : ℝ => z * totalSpin x ^ 2) h]
  rw [log_source, he, show ∀ a b c d : ℝ, a * (b + c) - d -
      (a*b - d + a * ((g * totalSpin x)^2/2)) =
      a * (c - (g * totalSpin x)^2/2) by intros; ring, abs_mul, abs_of_pos hm']
  apply (mul_le_mul_of_nonneg_left (logcosh_approx _) hm'.le).trans
  have hx : totalSpin x ^ 4 ≤ (n:ℝ)^4 := by
    simpa only [Even.pow_abs (by decide : Even 4)] using
      pow_le_pow_left₀ (abs_nonneg _) (spin_bound x) 4
  apply le_of_mul_le_mul_left _ (show 0 < 400 * (n:ℝ)^2 * m by positivity)
  have hh : (10 * (n:ℝ) * m * g^2)^2 = 49 := by rw [h]; norm_num
  linarith only [congrArg (fun z : ℝ => z * totalSpin x ^ 4) hh, hx, pow_nonneg hn'.le 4,
    mul_le_mul_of_nonneg_left hm (sq_nonneg (n:ℝ))]

def intercept (n m : ℕ) (g a : ℝ) :=
  log a + m * log 2 - log (norming n m g) - log (111/100)

lemma phase_error (hn : 0 < n) (h : 10 * n * m * g^2 = 7)
    (hm : 1000000 * (n:ℝ)^2 ≤ m) (hr : IsPMF r) {a : ℝ} {x : Cube n}
    (hx : r x ≠ 0) (ha : r x = a * source n m g x) :
    |center (r x) (tensor (marg r) x) - phase (marg r) (intercept n m g a) x| ≤ 1/1000000 := by
  have ha' : a ≠ 0 := by intro e; simp [e] at ha; exact hx ha
  have hp : tensor (marg r) x ≠ 0 := mt (ac_marg hr x) hx
  have hq : log (tensor (marg r) x) = logs (marg r) x :=
    log_prod (prod_ne_zero_iff.mp hp)
  rw [center, ha, log_mul ha' (source_pos _ _ _).ne', hq, phase, intercept]
  apply le_trans _ (source_error hn h hm x)
  apply le_of_eq
  congr 1
  ring

lemma divg_eq_KL {Ω : Type} [Fintype Ω] {p q : Ω → ℝ} (h : AbsCont p q) :
    Divergence.divg p q = log 2 * KL p q := by
  rw [Divergence.divg, KL, mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  have hl := (log_pos one_lt_two).ne'
  rw [lg_eq_log_div, log_div hx (mt (h x) hx)]
  field_simp

lemma cost_mean (hr : IsPMF r) :
    111/100 * (∑ x, tensor (marg r) x * pairedCost (marg r) r x) +
      log (111/100) - 11/100 = log 2 * tc r := by
  let Q := tensor (marg r)
  have hq : IsPMF Q := tensor_pmf (marg_pmf hr)
  have hx (x : Cube n) := cost_eq (hr.nonneg x) (hq.nonneg x) (ac_marg hr x)
  have he := sum_congr (s₁ := univ) rfl fun x _ => hx x
  rw [Divergence.sum_δ hr hq, divg_eq_KL (ac_marg hr), ← tc_eq_KL hr] at he
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, mass_one hr, mass_one hq,
    mul_one] at he
  exact he

def rate (a : ℝ) := 111/100 * (a-1/1000000) - 5640/1000000

theorem cell_bound {b : ℝ} (hn : 0 < n) (test : FairPrice n b) (h : 10 * n * m * g^2 = 7)
    (hm : 1000000 * (n:ℝ)^2 ≤ m) (hr : IsPMF r) (hc : IsCell (source n m g) r) :
    rate b * n ≤ 20757/100000 * bias (marg r) + n * log 2 * tc r := by
  obtain ⟨a, ha⟩ := hc
  have he := averaged_bound (c := intercept n m g a) hn test (marg_pmf hr)
    (fun x hx => phase_error (by omega) h hm hr hx ((ha x).resolve_left hx))
  have hb : 0 ≤ bias (marg r) := sum_nonneg fun _ _ => abs_nonneg _
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  unfold rate
  linarith only [he,hb,hn',mul_le_mul_of_nonneg_left log_scale hn',
    congrArg (fun x : ℝ => n*x) (cost_mean hr)]

end
end Solution.Field
