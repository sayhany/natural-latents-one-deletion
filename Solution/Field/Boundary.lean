import Solution.Field.BitEntropy
import Solution.Field.Heat

/-!
# Deterministic boundaries

Pair a word with its neighbor at the deleted coordinate. If their
labels agree, the expected effect of resampling cancels. Otherwise
the label reveals the bit and pays the full binary entropy.
-/

namespace Solution.Field
open stoch_to_det Signals Real Finset
noncomputable section

variable {n : ℕ} {p : Cube n → ℝ}
variable {β : Type} [Fintype β] [DecidableEq β] (code : Cube n → β)

def localLoss (a z : ℝ) := a * (log z - log a)

def boundary (p : Cube n → ℝ) (i : Fin n) (x : Cube n) :=
  if code (turn i x) = code x then 0 else localLoss (p x) (p x + p (turn i x))

omit [Fintype β] in
lemma recorded_mass (p : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    push (fun y => (code y, rest (dropOne i) y)) p (code x, rest (dropOne i) x) =
      if code (turn i x) = code x then p x + p (turn i x) else p x := by
  unfold push
  by_cases h : code (turn i x) = code x
  · have he : univ.filter (fun y => (code y, rest (dropOne i) y) =
        (code x, rest (dropOne i) x)) = {x,turn i x} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, same_rest, mem_insert, mem_singleton]
      exact ⟨fun h => h.2, fun hy => ⟨by rcases hy with rfl|rfl <;> first | rfl | exact h,hy⟩⟩
    rw [he, sum_pair (Ne.symm (turn_ne i x)), if_pos h]
  · have he : univ.filter (fun y => (code y, rest (dropOne i) y) =
        (code x, rest (dropOne i) x)) = {x} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, same_rest, mem_singleton]
      constructor
      · rintro ⟨ha,hb|rfl⟩
        · exact hb
        · exact False.elim (h ha)
      rintro rfl
      exact ⟨rfl,Or.inl rfl⟩
    rw [he, sum_singleton, if_neg h]

lemma boundary_sum {p : Cube n → ℝ} (hp : IsPMF p) (i : Fin n) :
    log 2 * condH code (rest (dropOne i)) p = ∑ x, boundary code p i x := by
  rw [condH, Hvar, Hvar, mul_sub, Divergence.entropy_log (isPMF_push hp),
    Divergence.entropy_log (isPMF_push hp)]
  let f := fun y => (code y, rest (dropOne i) y)
  let g := rest (dropOne i)
  rw [sum_push_mul f p (fun y => log (push f p y)), sum_push_mul g p (fun y => log (push g p y)),
    neg_sub_neg, ← sum_sub_distrib]
  unfold f g
  apply sum_congr rfl
  intro x _
  rw [recorded_mass, rest_mass, boundary]
  split <;> simp [localLoss, mul_sub]

lemma swap_increment (hp : ∀ x, 0 < p x) (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    p x * (f x - heat p i f x) =
      p x * p (turn i x) / (p x + p (turn i x)) * (f x - f (turn i x)) := by
  have h := add_pos (hp x) (hp (turn i x))
  unfold heat stay
  field_simp
  ring

lemma swap_bound (hp : ∀ x, 0 < p x) (h : IsPMF p)
    (i : Fin n) (f : β → Cube n → ℝ) (hf : ∀ v, Regular (f v)) :
    ∑ x, p x * (f (code x) x - heat p i (f (code x)) x) ≤
      condH code (rest (dropOne i)) p := by
  apply le_of_mul_le_mul_left _ (log_pos one_lt_two)
  rw [boundary_sum code h, mul_sum]
  apply pair_bound i
  intro x
  rw [swap_increment hp,swap_increment hp, boundary, boundary, turn_twice,
    add_comm (p (turn i x)), mul_comm (p (turn i x)) (p x)]
  by_cases he : code (turn i x) = code x
  · rw [he, if_pos rfl, if_pos rfl]
    exact le_of_eq (by ring)
  rw [if_neg he,if_neg (Ne.symm he)]
  apply le_trans _ (fiber_entropy (hp x) (hp (turn i x)))
  let w := p x * p (turn i x) / (p x + p (turn i x))
  have hw : 0 ≤ log 2 * w := mul_nonneg (log_pos one_lt_two).le
    (div_nonneg (mul_pos (hp _) (hp _)).le (add_pos (hp _) (hp _)).le)
  have h₁ := (le_abs_self _).trans ((hf (code x)).2 i x)
  have h₂ := (neg_le_abs _).trans ((hf (code (turn i x))).2 i x)
  rw [show 4*p x*p (turn i x)/(p x+p (turn i x)) = 4*w by unfold w; ring]
  change log 2 * (w * _) + log 2 * (w * _) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁ hw,mul_le_mul_of_nonneg_left h₂ hw]

end
end Solution.Field
