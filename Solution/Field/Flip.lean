import Solution.Field.Model
import Solution.Divergence

/-!
# Pairs of binary words differing at one site

Conditioning on the surviving coordinates gives an unordered pair.
We use its two orientations to average both prediction and recovery.
-/

namespace Solution.Field
open stoch_to_det Signals Real Finset
noncomputable section

variable {n : ℕ}

def opposite (b : Bit) : Bit := if b = 0 then 1 else 0

lemma opposite_twice (b : Bit) : opposite (opposite b) = b := by
  fin_cases b <;> rfl

lemma spin_opposite (b : Bit) : spin (opposite b) = -spin b := by
  fin_cases b <;> norm_num [opposite, spin]

def turn (i : Fin n) (x : Cube n) := Function.update x i (opposite (x i))

lemma turn_twice (i : Fin n) (x : Cube n) : turn i (turn i x) = x := by
  simp [turn, opposite_twice]

lemma turn_ne (i : Fin n) (x : Cube n) : turn i x ≠ x := by
  intro h
  have he := congrFun h i
  rw [turn, Function.update_self] at he
  generalize x i = b at he
  fin_cases b <;> simp [opposite] at he

lemma turn_sum (i : Fin n) (f : Cube n → ℝ) : ∑ x, f (turn i x) = ∑ x, f x :=
  Equiv.sum_comp (Function.Involutive.toPerm (turn i) (turn_twice i)) f

lemma same_rest (i : Fin n) (x y : Cube n) :
    rest (dropOne i) y = rest (dropOne i) x ↔ y = x ∨ y = turn i x := by
  constructor
  · intro he
    have hk (j : Fin n) (hj : j ≠ i) : y j = x j := by
      simpa [rest, dropOne, survivorBlockView, maskOn, hj] using congrFun he j
    by_cases h : y i = x i
    · exact Or.inl (funext fun j => by by_cases hj : j = i; exact hj.symm ▸ h; exact hk j hj)
    right
    funext j
    by_cases hj : j = i
    · subst j
      rw [turn, Function.update_self]
      generalize y i = a at h ⊢
      generalize x i = b at h ⊢
      fin_cases a <;> fin_cases b <;> first | rfl | exact (h rfl).elim
    simp [turn, hj, hk j hj]
  rintro (rfl|rfl)
  · rfl
  funext j
  by_cases hj : j = i <;> simp [rest, dropOne, survivorBlockView, maskOn, turn, hj]

lemma rest_mass (p : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    push (rest (dropOne i)) p (rest (dropOne i) x) = p x + p (turn i x) := by
  have he : univ.filter (fun y => rest (dropOne i) y = rest (dropOne i) x) = {x, turn i x} := by
    ext y
    simp [same_rest]
  rw [push, he, sum_pair (Ne.symm (turn_ne i x))]

lemma pair_average (i : Fin n) (f : Cube n → ℝ) :
    ∑ x, (f x + f (turn i x)) = 2 * ∑ x, f x := by
  rw [sum_add_distrib, turn_sum]
  ring

lemma pair_bound (i : Fin n) (f g : Cube n → ℝ)
    (h : ∀ x, f x + f (turn i x) ≤ g x + g (turn i x)) :
    ∑ x, f x ≤ ∑ x, g x := by
  have ht := sum_le_sum (s := univ) fun x _ => h x
  rw [pair_average, pair_average] at ht
  linarith only [ht]

lemma total_turn (i : Fin n) (x : Cube n) :
    totalSpin (turn i x) = totalSpin x - 2 * spin (x i) := by
  have he : (∑ j ∈ univ.erase i, spin (turn i x j)) = ∑ j ∈ univ.erase i, spin (x j) :=
    sum_congr rfl fun j hj => by simp [turn, (mem_erase.mp hj).1]
  unfold totalSpin
  rw [← sum_erase_add _ _ (mem_univ i), he, ← sum_erase_add _ (fun j => spin (x j)) (mem_univ i),
    turn, Function.update_self, spin_opposite]
  ring

lemma turn_comm {i j : Fin n} (h : i ≠ j) (x : Cube n) :
    turn i (turn j x) = turn j (turn i x) := by
  funext k
  by_cases hi : k = i
  · simp [turn, hi, h]
  by_cases hj : k = j <;> simp [turn, hi, hj, h.symm]

def reversed (x : Cube n) := fun i => opposite (x i)

lemma reverse_turn (i : Fin n) (x : Cube n) : reversed (turn i x) = turn i (reversed x) := by
  funext j
  by_cases h : j = i <;> simp [reversed,turn,h]

lemma source_reverse (m : ℕ) (g : ℝ) (x : Cube n) :
    source n m g (reversed x) = source n m g x := by
  simp only [source,potential,totalSpin,reversed,spin_opposite,sum_neg_distrib,mul_neg,cosh_neg]

lemma log_source (m : ℕ) (g : ℝ) (x : Cube n) :
    log (source n m g x) = m * (log 2 + log (cosh (g * totalSpin x))) - log (norming n m g) := by
  rw [source, log_div (potential_pos _ _ _).ne' (norming_pos _ _ _).ne', potential,
    log_pow, log_mul (by norm_num) (cosh_pos _).ne']

end
end Solution.Field
