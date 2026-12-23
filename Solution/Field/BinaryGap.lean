import Solution.FiniteLaw.Examples
import Solution.Field.Estimate
import Solution.Field.Stein.Price

/-!
# The binary witness and its absolute gap

Keep the conversion from the deterministic spin estimate to bits
separate, so it applies to the same explicit source at every budget.
-/

namespace Solution
open stoch_to_det A2Challenge Signals

namespace Field

lemma seventh_of_rate {n : ℕ} (hn : 13 ≤ n) {t : ℝ}
    (hl : rate (2493/25000 - 44/625*(n:ℝ)⁻¹) * n ≤ n * Real.log 2 * t) :
    1/7 < t := by
  have ht : (13:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith only [ht]
  have hlog := Real.log_pos one_lt_two
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ) * Real.log 2 by positivity)
  apply lt_of_lt_of_le _ hl
  have hmul := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'.le
  unfold rate
  rw [show (111/100 * (2493/25000 - 44/625*(n:ℝ)⁻¹ - 1/1000000) -
    5640/1000000)*n = 0.10504809*n - 0.078144 by field_simp; ring]
  linarith only [hmul,ht]

end Field

/-- One binary law witnesses both the linear gap and an absolute separation in bits. -/
theorem binary_gap (j : ℕ) :
    ∃ p : Law j 1, IsPMF p ∧ 3/10 * ((j:ℝ)+2) * tau p < T p ∧
      1/7 < T p ∧ ((j:ℝ)+2) * tau p < 101/200 := by
  rcases le_or_gt j 10 with h|h
  · exact FiniteLaw.small_gap j h
  have ht : 11 ≤ (j:ℝ) := by exact_mod_cast (show 11 ≤ j by omega)
  have hn : 0 < (j:ℝ)+2 := by positivity
  obtain ⟨p,hp,he,hl,hu⟩ := Field.separation (n := j + 2) (by omega)
    (Field.Stein.price (by omega)) (a := 3 / 10 * ((j:ℝ)+2)) (by positivity)
    (Field.saving (by omega)) (by
      unfold Field.rate
      push_cast
      field_simp
      nlinarith only [ht,sq_nonneg ((j:ℝ)-11)])
  have hT : 1/7 < T p := Field.seventh_of_rate (n := j+2) (by omega) hl
  push_cast at hu
  have hlog := Real.log_pos one_lt_two
  have hu' : ((j:ℝ)+2) * tau p < 101/200 := by
    apply lt_of_mul_lt_mul_left _ hlog.le
    change Real.log 2 * (((j:ℝ)+2) * deletionMaxTau (m := 1) p) < _
    linarith only [hu,Real.log_two_gt_d9,show 0 ≤ (741:ℝ)/1000 / ((j:ℝ)+2) by positivity]
  exact ⟨p,hp,he,hT,hu'⟩

end Solution
