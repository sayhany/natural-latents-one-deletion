import Solution.Field.Transport

/-!
# Mean absolute bias inside deterministic cells

Test each cell using the linear combination of spins with its own
signs of conditional means for coefficients. The expectation equals
the sum of their absolute values. Its edge oscillation is at most two.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n m : ℕ} {g : ℝ} {p : Cube n → ℝ}

def bias (q : Fin n → Bit → ℝ) := ∑ i, |q i 0 - q i 1|

def margin (r : Cube n → ℝ) (i : Fin n) := marg r i 0 - marg r i 1

lemma margin_mean (r : Cube n → ℝ) (i : Fin n) :
    ∑ x, r x * spin (x i) = margin r i := by
  change ∑ x, r x * spin (coordinateView i x) = _
  rw [← sum_push_mul, Fin.sum_univ_two]
  simp [margin,marg,spin,sub_eq_add_neg]

def favored (p : Bit → ℝ) : Bit := if p 1 ≤ p 0 then 0 else 1

lemma favored_sign (p : Bit → ℝ) : spin (favored p) * (p 0 - p 1) = |p 0 - p 1| := by
  rw [favored]
  split
  next h => simp [spin, abs_of_nonneg (sub_nonneg.mpr h)]
  next h => simp [spin, abs_of_nonpos (sub_nonpos.mpr (not_le.mp h).le)]

def linearTest (r : Cube n → ℝ) (x : Cube n) := ∑ i, spin (favored (marg r i)) * spin (x i)

lemma linear_regular (r : Cube n → ℝ) : Regular (linearTest r) := by
  constructor
  · intro x
    simp only [linearTest,reversed,spin_opposite,mul_neg,sum_neg_distrib]
  intro i x
  have he : linearTest r x - linearTest r (turn i x) = spin (favored (marg r i)) * (2 * spin (x i)) := by
    rw [linearTest, linearTest, ← sum_sub_distrib, sum_eq_single i]
    · rw [turn,Function.update_self,spin_opposite]
      ring
    · intro j _ h
      simp [turn,h]
    simp
  rw [he, abs_mul, abs_mul, abs_spin, abs_spin, abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  norm_num

lemma test_value (r : Cube n → ℝ) :
    ∑ x, r x * linearTest r x = bias (marg r) := by
  simp only [linearTest, mul_sum, mul_left_comm (r _) (spin (favored (marg r _)))]
  rw [sum_comm]
  simp only [← mul_sum, margin_mean]
  simp only [bias, margin, favored_sign]

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty (DeletionSet n 1)]

omit [Nonempty (DeletionSet n 1)] in
lemma code_value (hp : IsPMF p) (code : Cube n → β) :
    let V := NLatent.ofFunction hp code
    value p code (fun v => linearTest (V.comp v)) = ∑ v, V.prior v * bias (marg (V.comp v)) := by
  intro V
  let f (z : β × Cube n) := linearTest (V.comp z.1) z.2
  have h : ∑ z, V.joint z * f z = value p code (fun v => linearTest (V.comp v)) := by
    unfold V
    rw [NLatent.ofFunction_joint_eq_push]
    change ∑ z : β × Cube n, push (fun x => (code x,x)) p z * f z = _
    rw [sum_push_mul]
    rfl
  rw [← h, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [← test_value, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  exact mul_assoc _ _ _

theorem mean_bias (hn : 1 ≤ n) (h : 10 * n * m * g^2 = 7) (code : Cube n → β) :
    let V := NLatent.ofFunction (source_pmf n m g) code
    ∑ v, V.prior v * bias (marg (V.comp v)) ≤ 10/3*n*recoveryCost (source n m g) code := by
  intro V
  rw [← code_value]
  exact transport hn (source_pos m g) (source_pmf _ _ _) (source_reverse m g) (source_influence h)
    code _ (fun v => linear_regular (V.comp v))

end
end Solution.Field
