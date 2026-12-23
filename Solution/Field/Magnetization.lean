import Solution.Field.Model

/-!
# Pair correlation of the visible spins

Given the hidden layer the visible spins are independent with equal
mean. Their common off-diagonal moment is therefore the average
square of that mean. The second moment of the sum follows by
counting the diagonal terms.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n m : ℕ} {g : ℝ}

lemma branch_pair (s : ℝ) (i j : Fin n) (h : i ≠ j) :
    ∑ x, branch n s x * (spin (x i) * spin (x j)) = (tanh s)^2 := by
  let f (k : Fin n) (b : Bit) :=
    coin s b * ((if k = i then spin b else 1) * (if k = j then spin b else 1))
  have he (x : Cube n) : (∏ k, f k (x k)) = branch n s x * (spin (x i)*spin (x j)) := by
    simp only [f,prod_mul_distrib,branch,tensor,prod_ite_eq',mem_univ,↓reduceIte]
  have ht (k : Fin n) : (∑ b, f k b) =
      (if k = i then tanh s else 1) * (if k = j then tanh s else 1) := by
    by_cases hi : k = i
    · subst k
      simp [Fin.sum_univ_two,f,h,spin,← coin_avg,sub_eq_add_neg]
    by_cases hj : k = j
    · subst k
      simp [Fin.sum_univ_two,f,hi,spin,← coin_avg,sub_eq_add_neg]
    simpa [f,hi,hj] using (show ∑ b, coin s b = 1 from (coin_pmf s).total)
  simpa only [he,ht,prod_mul_distrib,prod_ite_eq',mem_univ,↓reduceIte,← sq]
    using (Fintype.prod_sum f).symm

lemma branch_overlap (s : ℝ) (i : Fin n) :
    ∑ x, branch n s x * (spin (x i)*totalSpin x) = 1 + (n-1:ℝ)*(tanh s)^2 := by
  have he (j : Fin n) :
      ∑ x, branch n s x * (spin (x i) * spin (x j)) =
        (tanh s)^2 + if i=j then 1-(tanh s)^2 else 0 := by
    by_cases h : i=j
    · subst j
      simp only [← sq,spin_sq, mul_one,mass_one (branch_pmf n s), ↓reduceIte]
      ring
    simp only [h,branch_pair s i j h,↓reduceIte,add_zero]
  simp only [totalSpin, mul_sum]
  rw [sum_comm]
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

lemma branch_second (n : ℕ) (s : ℝ) :
    ∑ x, branch n s x * totalSpin x ^ 2 =
      n * (1+((n:ℝ)-1)*(tanh s)^2) := by
  have he (x : Cube n) : totalSpin x ^ 2 = ∑ i, spin (x i)*totalSpin x := by
    rw [← sum_mul,sq]; rfl
  simp only [he,mul_sum]
  rw [sum_comm]
  simp only [branch_overlap,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def correlation (n m : ℕ) (g : ℝ) :=
  ∑ y, source m n g y * (tanh (g * totalSpin y))^2

lemma average_branch (m : ℕ) (g : ℝ) (f : Cube n → ℝ) :
    ∑ x, source n m g x * f x =
      ∑ y, source m n g y * ∑ x, branch n (g * totalSpin y) x * f x := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm (s := (univ : Finset (Cube m)))]
  simp only [← sum_mul]
  exact sum_congr rfl fun x _ => congrArg (· * f x) ((model n m g).mixture x).symm

lemma source_overlap (m : ℕ) (g : ℝ) (i : Fin n) :
    ∑ x, source n m g x * (spin (x i)*totalSpin x) =
      1+((n:ℝ)-1)*correlation n m g := by
  rw [average_branch m g]
  simp only [branch_overlap,mul_add,mul_one,sum_add_distrib,mass_one (source_pmf _ _ _),
    mul_left_comm (source _ _ _ _) ((n:ℝ)-1),← mul_sum,correlation]

lemma source_second (n m : ℕ) (g : ℝ) :
    ∑ x, source n m g x * totalSpin x ^ 2 =
      n * (1+((n:ℝ)-1)*correlation n m g) := by
  rw [average_branch m g]
  simp only [branch_second,mul_left_comm (source _ _ _ _) (n:ℝ),← mul_sum]
  simp only [mul_add,mul_one,sum_add_distrib,mass_one (source_pmf _ _ _),
    mul_left_comm (source _ _ _ _) ((n:ℝ)-1),← mul_sum,correlation]

def mixed (n m : ℕ) (g : ℝ) :=
  ∑ x, source n m g x * ((g * totalSpin x) * tanh (g * totalSpin x))

lemma mixed_eq (n m : ℕ) (g : ℝ) : m * mixed n m g =
    ∑ x : Cube n, ∑ y : Cube m, source n m g x * branch m (g*totalSpin x) y *
      (g*totalSpin x*totalSpin y) := by
  rw [mixed,mul_sum]
  apply sum_congr rfl
  intro x _
  have he (y : Cube m) : source n m g x * branch m (g*totalSpin x) y *
      (g*totalSpin x*totalSpin y) =
      source n m g x * (g*totalSpin x) * (branch m (g*totalSpin x) y * totalSpin y) := by ring
  simp only [he,← mul_sum,branch_spin]
  ring

lemma mixed_symm (n m : ℕ) (g : ℝ) : n * mixed m n g = m * mixed n m g := by
  rw [mixed_eq, mixed_eq, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [bayes g x y]
  ring

lemma tanh_moments (x : ℝ) :
    (tanh x)^2 ≤ x*tanh x ∧ x*tanh x ≤ x^2 ∧ x^2 ≤ (tanh x)^2 * (1+x^2) := by
  have hv : |tanh x| ≤ |x| := by
    rw [tanh_eq_sinh_div_cosh,abs_div,abs_sinh,abs_of_pos (cosh_pos _),
      ← cosh_abs x,← tanh_eq_sinh_div_cosh]
    simpa using mono_tail (abs_nonneg x)
  have he : 0 ≤ x*tanh x := by
    rw [tanh_eq_sinh_div_cosh,← mul_div_assoc]
    apply div_nonneg _ (cosh_pos _).le
    rcases le_total 0 x with h|h
    · exact mul_nonneg h (sinh_nonneg_iff.mpr h)
    exact mul_nonneg_of_nonpos_of_nonpos h (sinh_nonpos_iff.mpr h)
  have h₁ := mul_le_mul_of_nonneg_right hv (abs_nonneg (tanh x))
  have h₂ := mul_le_mul_of_nonneg_left hv (abs_nonneg x)
  rw [← sq, sq_abs, ← abs_mul, abs_of_nonneg he] at h₁
  rw [← sq, sq_abs, ← abs_mul, abs_of_nonneg he] at h₂
  refine ⟨h₁,h₂,?_⟩
  have ht : x^2 ≤ sinh x ^ 2 := by
    rw [sq_le_sq, abs_sinh]
    exact self_le_sinh_iff.mpr (abs_nonneg _)
  rw [tanh_eq_sinh_div_cosh,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),cosh_sq]
  linarith only [ht]

end
end Solution.Field
