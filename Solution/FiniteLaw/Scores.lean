import Solution.FiniteLaw.Entropy
import Solution.FiniteLaw.Columns

/-!
# Enclosing the scores of a finite table

The integral thresholds use the same units as the input weights.
When the input sums to a million, each unit is one millionth of a bit.
-/

namespace Solution.FiniteLaw
open stoch_to_det Finset

variable {d m k : ℕ} (X : Words d m) (p : Counts m) (q : Fin k → Counts m)

def depBox : Enclosure :=
  minus (total fun i => entropy p (fun s => X s i)) (entropy p X)

def lossBox (i : Fin d) : Enclosure := minus (entropy p X) (entropy p (erase X i))

def softBox (i : Fin d) : Enclosure :=
  plus (total fun j => depBox X (q j))
    (minus (lossBox X p i) (total fun j => lossBox X (q j) i))

def select (f : Fin m → Bool) : Counts m := fun i => if f i then p i else 0

def hardBox (f : Fin m → Bool) (i : Fin d) : Enclosure :=
  plus (depBox X (select p f))
    (minus (entropy p (fun s => (f s,erase X i s))) (entropy p (erase X i)))

theorem dep_bound : Bounds (depBox X p) (dep X (weights p)) :=
  (Bounds.sum fun i => entropy_bound p (fun s => X s i)).sub (entropy_bound p X)

theorem loss_bound (i : Fin d) : Bounds (lossBox X p i) (loss X (weights p) i) :=
  (entropy_bound p X).sub (entropy_bound p (erase X i))

theorem soft_bound (i : Fin d) :
    Bounds (softBox X p q i) (soft X (weights p) (fun j => weights (q j)) i) :=
  (Bounds.sum fun j => dep_bound X (q j)).add
    ((loss_bound X p i).sub (Bounds.sum fun j => loss_bound X (q j) i))

theorem hard_bound (f : Fin m → Bool) (i : Fin d) :
    Bounds (hardBox X p f i) (charge X (weights p) f i) := by
  have he : part (weights p) f = weights (select p f) := by
    funext s
    simp [part,weights,select]
  rw [charge,he]
  exact (dep_bound X (select p f)).add
    ((entropy_bound p (fun s => (f s,erase X i s))).sub (entropy_bound p (erase X i)))

def covers (a : Enclosure) (l : ℕ) := decide ((l:ℤ)*4194304 ≤ a false)

def within (a : Enclosure) (u : ℕ) := decide (a true ≤ (u:ℤ)*4194304)

lemma Bounds.lower {a : Enclosure} {x : ℝ} (h : Bounds a x) {l : ℕ} (ha : covers a l) :
    ↑l ≤ x := by
  have e : (l:ℝ)*4194304 ≤ a false := by
    exact_mod_cast (of_decide_eq_true ha : (l:ℤ)*4194304 ≤ a false)
  linarith only [h.1,e]

lemma Bounds.upper {a : Enclosure} {x : ℝ} (h : Bounds a x) {u : ℕ} (ha : within a u) :
    x ≤ ↑u := by
  have e : (a true:ℝ) ≤ u*4194304 := by
    exact_mod_cast (of_decide_eq_true ha : a true ≤ (u:ℤ)*4194304)
  linarith only [h.2,e]

end Solution.FiniteLaw
