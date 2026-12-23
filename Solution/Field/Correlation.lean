import Solution.Field.Magnetization

/-!
# A lower bound for the second moment

Estimate the squared hidden mean by its tangent at the hidden
field. The cross term can be averaged in either order, while the
two squared terms reduce to second moments in the two layers.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n m : ℕ} {g : ℝ}

def factor (n m : ℕ) (g : ℝ) := 1+((n:ℝ)-1)*correlation n m g

def fieldMoment (n m : ℕ) (g : ℝ) :=
  ∑ x, source n m g x * (g * totalSpin x)^2

lemma fieldMoment_eq (n m : ℕ) (g : ℝ) :
    fieldMoment n m g = g^2 * (n * factor n m g) := by
  simp only [fieldMoment,mul_pow,mul_left_comm (source _ _ _ _) (g^2),← mul_sum,
    source_second,factor]

lemma square_test (n m : ℕ) (g : ℝ) :
    2 * mixed n m g ≤ correlation m n g + fieldMoment n m g := by
  rw [mixed,correlation,fieldMoment,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  linarith only [mul_nonneg (source_pos m g x).le
    (sq_nonneg (tanh (g * totalSpin x) - g*totalSpin x))]

lemma correlation_nn (n m : ℕ) (g : ℝ) : 0 ≤ correlation n m g :=
  sum_nonneg fun y _ => mul_nonneg (source_pos n g y).le (sq_nonneg _)

lemma correlation_le (n m : ℕ) (g : ℝ) : correlation m n g ≤ fieldMoment n m g := by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    ((tanh_moments (g*totalSpin x)).1.trans (tanh_moments _).2.1) (source_pos _ _ _).le

lemma visible_small (hn : 0 < n) (h : 10 * n * m * g^2 = 7)
    (hm : 1000000 * (n:ℝ)^2 ≤ m) (x : Cube n) :
    (g*totalSpin x)^2 ≤ 1/1000000 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0:ℝ) < n := by positivity
  have hq : (0:ℝ) < m := by linarith only [hm,sq_pos_of_pos hp]
  have hs : totalSpin x ^ 2 ≤ (n:ℝ)^2 := by
    rw [sq_le_sq,abs_of_nonneg hp.le]
    exact spin_bound x
  apply le_of_mul_le_mul_left _ (show 0 < 10 * (n:ℝ) * m by positivity)
  rw [mul_pow,← mul_assoc, h]
  linarith only [hm,hs,mul_le_mul_of_nonneg_right hn' hq.le,sq_nonneg (n:ℝ)]

lemma mixed_lower (hn : 0 < n) (h : 10 * n * m * g^2 = 7)
    (hm : 1000000 * (n:ℝ)^2 ≤ m) :
    999999/1000000 * fieldMoment n m g ≤ mixed n m g := by
  rw [mixed,fieldMoment,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (source_pos m g x).le
  obtain ⟨h₁,h₂,h₃⟩ := tanh_moments (g*totalSpin x)
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (visible_small hn h hm x)
    (sq_nonneg (tanh (g * totalSpin x)))]

lemma factor_bound (hn : 0 < n) (h : 10 * n * m * g^2 = 7)
    (hm : 1000000 * (n:ℝ)^2 ≤ m) :
    3/10*(n:ℝ) + 7/10 ≤ (900014/10000000*n + 9099986/10000000) * factor n m g := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₁ : m * fieldMoment n m g = 7/10 * factor n m g := by
    rw [fieldMoment_eq]
    linear_combination factor n m g / 10 * h
  have h₂ : n * fieldMoment m n g = 7/10 * factor m n g := by
    rw [fieldMoment_eq]
    linear_combination factor m n g / 10 * h
  have h₃ : factor m n g ≤ 1 + m * fieldMoment n m g := by
    unfold factor
    linarith only [mul_le_mul_of_nonneg_left (correlation_le n m g)
      (Nat.cast_nonneg (α := ℝ) m),correlation_nn m n g]
  have h₄ := mul_le_mul_of_nonneg_left (square_test m n g) (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_add,mul_left_comm (n:ℝ) 2,mixed_symm,h₂] at h₄
  have h₅ : 9099986/10000000*factor n m g - 7/10 ≤ n * correlation n m g := by
    linarith only [h₁,h₃,h₄,mul_le_mul_of_nonneg_left (mixed_lower hn h hm)
      (Nat.cast_nonneg (α := ℝ) m)]
  have he := mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr hn')
  unfold factor at *
  linarith only [he]

end
end Solution.Field
