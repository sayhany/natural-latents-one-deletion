import Solution.Field.Scalar
import Solution.Field.Predict

/-!
# Two layers of binary spins

Take n visible and m hidden spins, with log density proportional to
the product of the two sums of spins. Either layer, conditioned on the
other, has independent coordinates. The field in each conditional
distribution depends only on the sum of the opposite layer.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n m : ℕ} {g : ℝ}

def potential (m : ℕ) (g : ℝ) (x : Cube n) := (2 * cosh (g * totalSpin x)) ^ m

def norming (n m : ℕ) (g : ℝ) := ∑ x : Cube n, potential m g x

def source (n m : ℕ) (g : ℝ) (x : Cube n) := potential m g x / norming n m g

lemma potential_pos (m : ℕ) (g : ℝ) (x : Cube n) : 0 < potential m g x :=
  pow_pos (mul_pos zero_lt_two (cosh_pos _)) _

lemma norming_pos (n m : ℕ) (g : ℝ) : 0 < norming n m g :=
  sum_pos (fun x _ => potential_pos _ _ _) univ_nonempty

lemma source_pos (m : ℕ) (g : ℝ) (x : Cube n) : 0 < source n m g x :=
  div_pos (potential_pos _ _ _) (norming_pos _ _ _)

lemma source_pmf (n m : ℕ) (g : ℝ) : IsPMF (source n m g) := by
  refine ⟨fun x => (source_pos _ _ x).le, ?_⟩
  simp only [mass, source, ← sum_div]
  exact div_self (norming_pos n m g).ne'

lemma potential_branch (g : ℝ) (x : Cube n) (y : Cube m) :
    potential m g x * branch m (g * totalSpin x) y =
      exp (g * totalSpin x * totalSpin y) := by
  rw [branch_exp, ← mul_assoc, show potential m g x * base m (g * totalSpin x) = 1 from
    mul_inv_cancel₀ (potential_pos m g x).ne', one_mul]
  rfl

lemma norming_expand (n m : ℕ) (g : ℝ) :
    norming n m g = ∑ x : Cube n, ∑ y : Cube m, exp (g * totalSpin x * totalSpin y) := by
  simp only [← potential_branch, ← mul_sum, fun s => mass_one (branch_pmf m s), mul_one]
  rfl

lemma norming_symm (n m : ℕ) (g : ℝ) : norming n m g = norming m n g := by
  rw [norming_expand, norming_expand m n, sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring_nf

lemma bayes (g : ℝ) (x : Cube n) (y : Cube m) :
    source m n g y * branch n (g * totalSpin y) x =
      source n m g x * branch m (g * totalSpin x) y := by
  rw [source, source, div_mul_eq_mul_div, div_mul_eq_mul_div,
    potential_branch, potential_branch, norming_symm]
  ring_nf

def model (n m : ℕ) (g : ℝ) : NLatent (source n m g) where
  ι := Cube m
  fin := inferInstance
  dec := inferInstance
  prior := source m n g
  prior_isPMF := source_pmf _ _ _
  comp := fun y => branch n (g * totalSpin y)
  comp_isPMF := fun _ => branch_pmf _ _
  mixture := by
    intro x
    simp_rw [bayes g x]
    rw [← mul_sum, mass_one (branch_pmf _ _), mul_one]

def without (D : DeletionSet n 1) (x : Cube n) :=
  ∑ j ∈ D.valᶜ, spin (x j)

lemma without_rest (D : DeletionSet n 1) (x : Cube n) :
    without D (rest D x) = without D x := by
  refine sum_congr rfl fun j hj => ?_
  simp [rest, survivorBlockView, maskOn, hj, mem_compl.mp hj]

lemma without_eq (i : Fin n) (x : Cube n) :
    without (dropOne i) x = totalSpin x - spin (x i) := by
  have h : ({i} : Finset (Fin n))ᶜ = univ.erase i := by ext; simp
  rw [without, dropOne]
  simp only [h]
  exact eq_sub_of_add_eq (sum_erase_add _ (fun j => spin (x j)) (mem_univ i))

end
end Solution.Field
