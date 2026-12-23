import Solution.FiniteLaw.Log

/-!
# Integer enclosures for pushforward entropies

Use weights before normalization. Each observation contributes its
weight times the binary logarithm of the total divided by the mass
of its fiber. Both masses can be counted with natural numbers.
-/

namespace Solution.FiniteLaw
open stoch_to_det Finset

abbrev Counts (m : ℕ) := Fin m → ℕ
abbrev Enclosure := Bool → ℤ

def Bounds (a : Enclosure) (x : ℝ) : Prop :=
    (a false : ℝ) ≤ 4194304*x ∧ 4194304*x ≤ (a true : ℝ)

def minus (a b : Enclosure) : Enclosure := fun u => a u - b (!u)

def plus (a b : Enclosure) : Enclosure := fun u => a u + b u

variable {a b : Enclosure} {x y : ℝ} {m : ℕ}

lemma Bounds.sub (ha : Bounds a x) (hb : Bounds b y) : Bounds (minus a b) (x-y) := by
  unfold Bounds minus
  simp only [Int.cast_sub,Bool.not_true,Bool.not_false]
  unfold Bounds at *
  constructor <;> linarith only [ha,hb]

lemma Bounds.add (ha : Bounds a x) (hb : Bounds b y) : Bounds (plus a b) (x+y) := by
  unfold Bounds plus
  simp only [Int.cast_add]
  unfold Bounds at *
  constructor <;> linarith only [ha,hb]

def total (f : Fin m → Enclosure) : Enclosure :=
  fun u => (List.ofFn fun i => f i u).sum

lemma Bounds.sum {f : Fin m → Enclosure} {g : Fin m → ℝ} (hf : ∀ i, Bounds (f i) (g i)) :
    Bounds (total f) (∑ i, g i) := by
  simp only [Bounds,total,List.sum_ofFn,Int.cast_sum,mul_sum]
  exact ⟨sum_le_sum fun i _ => (hf i).1,sum_le_sum fun i _ => (hf i).2⟩

def size (p : Counts m) := (List.ofFn p).sum

def weights (p : Counts m) (i : Fin m) : ℝ := p i

lemma mass_weights (p : Counts m) : mass (weights p) = size p := by
  simp [mass,weights,size,List.sum_ofFn]

lemma weights_nn (p : Counts m) : IsFinMeas (weights p) := fun _ => Nat.cast_nonneg _

variable {γ : Type} [DecidableEq γ]

def fiber (p : Counts m) (f : Fin m → γ) (i : Fin m) :=
  size fun j => if f j = f i then p j else 0

def term (p : Counts m) (f : Fin m → γ) (i : Fin m) : Enclosure :=
  fun u => if p i = 0 then 0 else p i * (logTick u (size p) - logTick (!u) (fiber p f i))

def entropy (p : Counts m) (f : Fin m → γ) := total (term p f)

lemma fiber_pos (p : Counts m) (f : Fin m → γ) (i : Fin m) (hi : 0 < p i) :
    0 < fiber p f i := by
  rw [fiber,size,List.sum_ofFn]
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,by simpa using hi⟩

lemma term_bound (p : Counts m) (f : Fin m → γ) (i : Fin m) :
    Bounds (term p f i) (weights p i * lg (size p / (fiber p f i:ℝ))) := by
  rcases Nat.eq_zero_or_pos (p i) with h|h
  · simp [Bounds,term,weights,h]
  have hm : 0 < size p := by
    rw [size,List.sum_ofFn]
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,h⟩
  have hh := tick_ratio hm (fiber_pos p f i h)
  simp only [Bounds,term,weights,if_neg h.ne',Bool.not_false,Bool.not_true,Int.cast_mul,
    Int.cast_natCast,mul_left_comm (4194304:ℝ) (p i:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg _)⟩

lemma entropy_bound [Fintype γ] (p : Counts m) (f : Fin m → γ) :
    Bounds (entropy p f) (Hvar f (weights p)) := by
  have hf (i : Fin m) : push f (weights p) (f i) = fiber p f i := by
    simp [push,sum_filter,weights,fiber,size,List.sum_ofFn]
  rw [Hvar,H,mass_push,mass_weights,
    sum_push_mul f _ (fun x => lg (size p / push f (weights p) x))]
  simp_rw [hf]
  exact Bounds.sum (term_bound p f)

end Solution.FiniteLaw
