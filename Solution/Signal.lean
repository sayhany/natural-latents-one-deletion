import Solution.Products
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Binary spins in a uniform field

The two-layer model will use the same exponential family for both
conditional distributions.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

def spin (b : Bit) : ℝ := if b = 0 then 1 else -1

def coin (s : ℝ) (b : Bit) := exp (s * spin b) / (2 * cosh s)

lemma coin_pos (s : ℝ) (b : Bit) : 0 < coin s b :=
  div_pos (exp_pos _) (mul_pos zero_lt_two (cosh_pos _))

lemma coin_pmf (s : ℝ) : IsPMF (coin s) := by
  refine ⟨fun b => (coin_pos s b).le, ?_⟩
  have h := cosh_pos s
  rw [mass, Fin.sum_univ_two]
  simp only [coin, spin, if_true, one_ne_zero, if_false, mul_one, mul_neg, ← add_div]
  rw [show exp s + exp (-s) = 2 * cosh s by rw [cosh_eq]; ring]
  exact div_self (by positivity)

variable {n : ℕ}

def branch (n : ℕ) (s : ℝ) := tensor (fun _ : Fin n => coin s)

lemma branch_pmf (n : ℕ) (s : ℝ) : IsPMF (branch n s) :=
  tensor_pmf (fun _ => coin_pmf s)

def base (n : ℕ) (s : ℝ) := ((2 * cosh s) ^ n)⁻¹

lemma base_pos (n : ℕ) (s : ℝ) : 0 < base n s :=
  inv_pos.mpr (pow_pos (mul_pos zero_lt_two (cosh_pos s)) n)

lemma branch_exp (s : ℝ) (x : Cube n) :
    branch n s x = base n s * exp (s * ∑ i, spin (x i)) := by
  unfold branch tensor coin base
  rw [prod_div_distrib, mul_sum, Real.exp_sum]
  simp only [prod_const, card_univ, Fintype.card_fin]
  ring

end
end Solution.Signals
