import Solution.Field.Fair

/-!
# A centered difference for the fair walk

For k fair signs write h = 1 / √k. On the lattice of normalized sums
each right edge has the same total weight as the same edge traversed
leftwards. Thus any function on the midpoints gives a test of mean zero.
-/

namespace Solution.Field.Stein
open stoch_to_det Signals Finset Real
noncomputable section

variable {n : ℕ} {S : Finset (Fin n)} {h : ℝ}

def diff (h : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  ((1-h*y)*f (y+h) - (1+h*y)*f (y-h))/(2*h)

lemma turn_walk {i : Fin n} (hi : i ∈ S) (x : Cube n) :
    walk S (turn i x) = walk S x - 2 * spin (x i) := by
  have he : (∑ j ∈ S.erase i, spin (turn i x j)) = ∑ j ∈ S.erase i, spin (x j) :=
    sum_congr rfl fun j hj => by simp [turn, (mem_erase.mp hj).1]
  unfold walk
  rw [← sum_erase_add _ _ hi, he, ← sum_erase_add _ (fun j => spin (x j)) hi,
    turn, Function.update_self, spin_opposite]
  ring

lemma balance (S : Finset (Fin n)) (h : ℝ) (f : ℝ → ℝ) :
    (∑ x, fair n x * ((S.card:ℝ) - walk S x) * f (h*walk S x + h)) =
    ∑ x, fair n x * ((S.card:ℝ) + walk S x) * f (h*walk S x - h) := by
  have hu (i : Fin n) (hi : i ∈ S) :
      (∑ x, fair n x * (1 - spin (x i)) * f (h*walk S x + h)) =
      ∑ x, fair n x * (1 + spin (x i)) * f (h*walk S x - h) := by
    rw [← turn_sum i (fun x => fair n x * (1 + spin (x i)) * f (h*walk S x - h))]
    apply sum_congr rfl
    intro x _
    rw [show fair n (turn i x) = fair n x from rfl, turn_walk hi, turn, Function.update_self,
      spin_opposite, ← sub_eq_add_neg]
    unfold spin
    split
    · simp
    · rw [show h*(walk S x - 2*(-1))-h=h*walk S x+h by ring]
  have hh := sum_congr (s₁ := S) rfl hu
  rw [sum_comm, sum_comm (s := S)] at hh
  simpa only [← sum_mul, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    mul_one,walk] using hh

lemma centered (hs : h^2 * S.card = 1) (f : ℝ → ℝ) :
    fairMean S (fun x => diff h f (h*x)) = 0 := by
  have he (x : Cube n) :
      fair n x * diff h f (h * walk S x) = h^2 *
      (fair n x * ((S.card:ℝ) - walk S x) * f (h*walk S x + h) -
        fair n x * ((S.card:ℝ) + walk S x) * f (h*walk S x - h)) / (2*h) := by
    rw [diff, ← mul_div_assoc]
    congr 1
    linear_combination fair n x * (f (h*walk S x - h) - f (h*walk S x + h)) * hs
  simp only [fairMean, he, ← sum_div, ← mul_sum, sum_sub_distrib, balance, sub_self, mul_zero,
    zero_div]

lemma support (hs : h^2 * S.card = 1) (x : Cube n) :
    |h * (h * walk S x)| ≤ 1 := by
  have he : |walk S x| ≤ S.card := by
    unfold walk
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [show ∀ b, |spin b| = 1 by intro b; unfold spin; split <;> simp, sum_const,
      nsmul_eq_mul, mul_one]
    exact le_rfl
  rw [← mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq hs

lemma second (S : Finset (Fin n)) : fairMean S (fun x => x^2) = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [fair_empty]
  | @insert i S hi ih =>
    rw [fair_step hi, card_insert_of_notMem hi]
    simp only [show ∀ x : ℝ, ((x+1)^2+(x-1)^2)/2 = x^2+1 by intro x; ring,
      mul_add, mul_one, sum_add_distrib, mass_one (fair_pmf n), Nat.cast_add, Nat.cast_one]
    exact congrArg (· + 1) ih

end
end Solution.Field.Stein
