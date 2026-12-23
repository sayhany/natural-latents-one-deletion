import Solution.Field.Influence

/-!
# Single-site resampling contracts oscillations

Averaging a function over one missing spin erases that coordinate's
influence. The sum of the increases in the other coordinates is at
most two thirds of the original influence.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n : ℕ} {p : Cube n → ℝ} {f : Cube n → ℝ}

def Regular (f : Cube n → ℝ) := (∀ x, f (reversed x) = -f x) ∧
  ∀ (i : Fin n) (x : Cube n), |f x - f (turn i x)| ≤ 2

def flipSet (S : Finset (Fin n)) (x : Cube n) := fun i => if i ∈ S then opposite (x i) else x i

lemma Regular.bounded (hf : Regular f) (x : Cube n) : f x ≤ n := by
  have ht (S : Finset (Fin n)) : f x - f (flipSet S x) ≤ 2 * S.card := by
    induction S using Finset.induction_on with
    | empty => simp [show flipSet ∅ x = x by ext; simp [flipSet]]
    | @insert i S hi ih =>
      have he : flipSet (insert i S) x = turn i (flipSet S x) := by
        ext j
        by_cases h : j = i <;> simp [flipSet,h,turn,hi]
      rw [he,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith only [ih,(le_abs_self _).trans (hf.2 i (flipSet S x))]
  have h := ht univ
  rw [show flipSet univ x = reversed x by ext; simp [flipSet,reversed], hf.1,
    card_univ,Fintype.card_fin] at h
  linarith only [h]

def heat (p : Cube n → ℝ) (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :=
  stay p i x * f x + (1-stay p i x) * f (turn i x)

lemma stay_range (hp : ∀ x, 0 < p x) (i : Fin n) (x : Cube n) :
    0 ≤ stay p i x ∧ stay p i x ≤ 1 :=
  ⟨div_nonneg (hp _).le (add_pos (hp _) (hp _)).le,
    (div_le_one (add_pos (hp _) (hp _))).mpr (le_add_of_nonneg_right (hp _).le)⟩

lemma stay_turn (hp : ∀ x, 0 < p x) (i : Fin n) (x : Cube n) :
    stay p i (turn i x) = 1 - stay p i x := by
  rw [stay,turn_twice,stay,add_comm (p (turn i x))]
  have h := add_pos (hp x) (hp (turn i x))
  field_simp
  ring

lemma heat_turn (hp : ∀ x, 0 < p x) (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    heat p i f (turn i x) = heat p i f x := by
  rw [heat,heat,turn_twice,stay_turn hp]
  ring

lemma heat_reverse (hs : ∀ x, p (reversed x) = p x) (hf : Regular f) (i : Fin n) (x : Cube n) :
    heat p i f (reversed x) = -heat p i f x := by
  simp only [heat,stay,← reverse_turn,hs,hf.1]
  ring

lemma heat_edge (hp : ∀ x, 0 < p x) (hf : Regular f) (i j : Fin n) (hij : i ≠ j)
    (x : Cube n) : |heat p i f x - heat p i f (turn j x)| ≤
      2 + 2 * |stay p i x - stay p i (turn j x)| := by
  let a := stay p i x
  let b := stay p i (turn j x)
  let y := turn j x
  have ha : 0 ≤ a := (stay_range hp i x).1
  have ha' : 0 ≤ 1-a := sub_nonneg.mpr (stay_range hp i x).2
  have he : heat p i f x - heat p i f (turn j x) =
      a * (f x - f (turn j x)) + (1-a) * (f (turn i x) - f (turn j (turn i x))) +
        (a-b) * (f y - f (turn i y)) := by
    unfold a b y heat
    rw [turn_comm hij x]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg ha']
    linarith only [mul_le_mul_of_nonneg_left (hf.2 j x) ha,
      mul_le_mul_of_nonneg_left (hf.2 j (turn i x)) ha']
  · rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hf.2 i y) (abs_nonneg _)

def smooth (p : Cube n → ℝ) (f : Cube n → ℝ) (x : Cube n) :=
  (∑ i, heat p i f x) / ((n:ℝ)-3/10)

lemma radius_pos (hn : 1 ≤ n) : 0 < (n:ℝ)-3/10 := by
  linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn]

lemma smooth_regular (hn : 1 ≤ n) (hp : ∀ x, 0 < p x) (hs : ∀ x, p (reversed x) = p x)
    (hc : Influence p) (hf : Regular f) : Regular (smooth p f) := by
  constructor
  · intro x
    simp only [smooth, heat_reverse hs hf, sum_neg_distrib, neg_div]
  intro j x
  have hn' : 0 < (n:ℝ) := by positivity
  have hd (i : Fin n) : (n:ℝ) * |heat p i f x - heat p i f (turn j x)| ≤
      2*(n:ℝ) + 7/5 - (if i = j then 2*(n:ℝ) else 0) := by
    by_cases h : i = j
    · subst i
      rw [heat_turn hp,sub_self,abs_zero,if_pos rfl]
      linarith
    rw [if_neg h]
    linarith only [mul_le_mul_of_nonneg_left (heat_edge hp hf i j h x) hn'.le, hc i j h x]
  have hh := sum_le_sum (s := univ) fun i _ => hd i
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq', mem_univ, if_true] at hh
  rw [smooth,smooth,← sub_div,abs_div,abs_of_pos (radius_pos hn),
    div_le_iff₀ (radius_pos hn),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_of_mul_le_mul_left _ hn'
  linarith only [hh]

end
end Solution.Field
