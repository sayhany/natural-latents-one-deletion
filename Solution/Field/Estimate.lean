import Solution.Field.Refine
import Solution.Field.Likelihood

/-!
# The finite mean-field witnesses

Average the cell bound over a deterministic code. Each unit spent on
recovery reduces the cost of the cell test by less than one unit. This
gives a lower bound for the infimum with no restriction on the code.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n : ℕ}
variable {b : ℝ} {m : ℕ} {g : ℝ} [Nonempty (DeletionSet n 1)]

lemma hard_estimate (hn : 0 < n) (test : FairPrice n b) (h : 10 * n * m * g^2 = 7)
    (hm : 1000000 * (n:ℝ)^2 ≤ m)
    {β : Type} [Fintype β] [DecidableEq β] (code : Cube n → β) :
    rate b * n ≤
      (n:ℝ) * log 2 * deletionMaxHardScore (m := 1) (source n m g) code := by
  have hp := source_pmf n m g
  let V := NLatent.ofFunction hp code
  have hv (v : V.ι) :
      rate b * n * V.prior v ≤
        20757/100000 * (V.prior v * bias (marg (V.comp v))) +
        (n:ℝ) * log 2 * (V.prior v * tc (V.comp v)) := by
    by_cases hz : V.prior v = 0
    · simp [hz]
    have hu := cell_bound hn test h hm (V.comp_isPMF v)
      (isCell_ofFunction hp code v hz)
    linarith only [mul_le_mul_of_nonneg_right hu (V.prior_isPMF.nonneg v)]
  have he := sum_le_sum (s := univ) fun v _ => hv v
  simp only [sum_add_distrib, ← mul_sum, mass_one V.prior_isPMF] at he
  have ht := mean_bias (by omega) h code
  have ha := mul_le_mul_of_nonneg_right (show 6919/10000 ≤ log 2 by linarith only [log_two_gt_d9])
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (rec_nn hp code))
  rw [deletionMaxHardScore, hard_tc hp code]
  change _ ≤ (n:ℝ) * log 2 *
    ((∑ v, V.prior v * tc (V.comp v)) + recoveryCost (source n m g) code)
  unfold V at *
  linarith only [he, ht, ha]

theorem hard_bound (hn : 0 < n) (test : FairPrice n b) (h : 10 * n * m * g^2 = 7)
    (hm : 1000000 * (n:ℝ)^2 ≤ m) :
    rate b * n ≤
      (n:ℝ) * log 2 * deletionMaxT (m := 1) (source n m g) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl := log_pos one_lt_two
  rw [← div_le_iff₀' (by positivity), deletionMaxT,
    dif_pos (source_pmf _ _ _)]
  apply le_ciInf
  intro code
  rw [div_le_iff₀' (by positivity)]
  exact hard_estimate hn test h hm code

omit [Nonempty (DeletionSet n 1)] in
/-- A single finite calibration works for every deletion budget. -/
lemma spin_parameters (hn : 0 < n) :
    ∃ (M : ℕ) (g : ℝ), 10 * (n:ℝ) * M * g^2 = 7 ∧ 1000000 * (n:ℝ)^2 ≤ M := by
  let m := 1000000 * n^2
  let g := √(7 / (10 * (n:ℝ) * m))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : 1000000 * (n:ℝ)^2 ≤ m := by simp [m]
  have hm' : 0 < (m:ℝ) := by linarith only [sq_pos_of_pos hn', hm]
  have h : 10 * n * m * g^2 = 7 := by
    rw [show g = √(7 / (10 * (n:ℝ) * m)) from rfl, sq_sqrt (by positivity)]
    field_simp
  exact ⟨m, g, h, hm⟩

theorem separation (hn : 0 < n) (test : FairPrice n b) {a : ℝ} (ha : 0 ≤ a)
    {r : ℝ} (hs : Saving n r) (he : 7/20 * (1-r/n) * a < rate b * n) :
    ∃ p : Cube n → ℝ, IsPMF p ∧
      a * deletionMaxTau (m := 1) p < deletionMaxT (m := 1) p ∧
      rate b * n ≤ n * log 2 * deletionMaxT (m := 1) p ∧
      n * log 2 * deletionMaxTau (m := 1) p ≤ 7/20 * (1-r/n) := by
  obtain ⟨m, g, h, hm⟩ := spin_parameters hn
  have hn' : 0 < (n:ℝ) := by positivity
  refine ⟨source n m g, source_pmf _ _ _, ?_, hard_bound hn test h hm,
    stochastic_bound hn h hm hs⟩
  have hl := log_pos one_lt_two
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ) * log 2 by positivity)
  apply lt_of_lt_of_le _ (hard_bound hn test h hm)
  linarith only [mul_le_mul_of_nonneg_left (stochastic_bound hn h hm hs) ha, he]

end
end Solution.Field
