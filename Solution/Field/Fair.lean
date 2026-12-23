import Solution.Field.Flip

/-!
# Sums of independent fair signs

Pairing each word with a single-coordinate flip gives a recurrence on
the number of summands. This recurrence determines all moments used below.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n : ℕ} {S : Finset (Fin n)} {i : Fin n}

def fair (n : ℕ) := tensor (fun _ : Fin n => fun _ => (1:ℝ)/2)

lemma fair_pmf (n : ℕ) : IsPMF (fair n) := by
  apply tensor_pmf
  intro i
  exact ⟨fun _ => by norm_num, by norm_num [mass, Fin.sum_univ_two]⟩

def walk (S : Finset (Fin n)) (x : Cube n) := ∑ i ∈ S, spin (x i)

lemma walk_step (hi : i ∉ S) (f : ℝ → ℝ) (x : Cube n) :
    f (walk (insert i S) x) + f (walk (insert i S) (turn i x)) =
      f (walk S x + 1) + f (walk S x - 1) := by
  have hh : walk S (turn i x) = walk S x := by
    unfold walk
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [turn, hji]
  have he (y : Cube n) : walk (insert i S) y = walk S y + spin (y i) := by
    rw [walk, sum_insert hi, add_comm, walk]
  rw [he, he, hh, show spin (turn i x i) = - spin (x i) by
    rw [turn, Function.update_self, spin_opposite], sub_eq_add_neg]
  unfold spin
  split
  · rfl
  · rw [neg_neg, add_comm]

def fairMean (S : Finset (Fin n)) (f : ℝ → ℝ) := ∑ x, fair n x * f (walk S x)

lemma fair_step (hi : i ∉ S) (f : ℝ → ℝ) :
    fairMean (insert i S) f = ∑ x, fair n x * ((f (walk S x + 1) + f (walk S x - 1))/2) := by
  have h := turn_sum i (fun x => fair n x * f (walk (insert i S) x))
  have he := sum_congr (s₁ := univ) rfl fun x _ => congrArg (fun t => fair n x * t) (walk_step hi f x)
  have hh (x : Cube n) : fair n (turn i x) = fair n x := rfl
  simp only [hh, mul_add, sum_add_distrib] at he h
  simp only [fairMean, mul_add, ← mul_div_assoc, ← sum_div, sum_add_distrib]
  linarith only [he,h]

lemma fair_empty (n : ℕ) (f : ℝ → ℝ) : fairMean (∅ : Finset (Fin n)) f = f 0 := by
  simp only [fairMean, walk, sum_empty, ← sum_mul, mass_one (fair_pmf n), one_mul]

end
end Solution.Field
