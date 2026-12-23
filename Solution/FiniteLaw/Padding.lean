import Solution.Hard

/-!
# Adding constant coordinates to a binary law

A table lists words in its rows. Appending constants preserves the
total correlation, the deletion charges on the active sites, and all
conditional entropies of a code after an active deletion. The new
deletions carry zero information.
-/

namespace Solution.FiniteLaw
open stoch_to_det Signals Finset FiniteInfo

abbrev Words (d m : ℕ) := Fin m → Cube d

variable {d m : ℕ} (X : Words d m)

def erase (i : Fin d) (s : Fin m) : Cube d :=
  fun j => if j = i then 0 else X s j

def pad (t : ℕ) (s : Fin m) : Cube (d+t) :=
  fun j => if h : j.val < d then X s ⟨j.val,h⟩ else 0

lemma pad_active (t : ℕ) (s : Fin m) (i : Fin d) :
    pad X t s (Fin.castAdd t i) = X s i := by simp [pad,i.isLt]

lemma pad_constant (t : ℕ) (s : Fin m) (i : Fin t) :
    pad X t s (Fin.natAdd d i) = 0 := by simp [pad]

lemma pad_eq (t : ℕ) (s u : Fin m) :
    pad X t s = pad X t u ↔ X s = X u := by
  constructor
  · intro h
    funext i
    rw [← pad_active X t s,← pad_active X t u,h]
  intro h
  funext i
  simp [pad,h]

lemma rest_active (t : ℕ) (i : Fin d) (s : Fin m) :
    rest (dropOne (Fin.castAdd t i)) (pad X t s) = pad (erase X i) t s := by
  funext j
  by_cases h : j.val < d
  · let l : Fin d := ⟨j.val,h⟩
    have hj : j = Fin.castAdd t l := rfl
    rw [hj]
    simp [rest,survivorBlockView,maskOn,dropOne,pad_active,erase]
  have hj : j ≠ Fin.castAdd t i := by
    intro he
    exact h (he ▸ i.isLt)
  simp [pad,h,rest,survivorBlockView,maskOn,dropOne,hj]

lemma rest_constant (t : ℕ) (i : Fin t) (s : Fin m) :
    rest (dropOne (Fin.natAdd d i)) (pad X t s) = pad X t s := by
  funext j
  by_cases h : j = Fin.natAdd d i
  · subst j
    simp [rest,dropOne,survivorBlockView,maskOn,pad_constant]
  simp [rest,dropOne,survivorBlockView,maskOn,h]

noncomputable section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma by_fiber (f : Fin m → α) (p : Fin m → ℝ) :
    Hvar f p = ∑ i, p i * lg (mass p / ∑ j, if f j = f i then p j else 0) := by
  rw [Hvar,H,mass_push,sum_push_mul f p (fun a => lg (mass p / push f p a))]
  simp only [push,sum_filter]

lemma same_H (p : Fin m → ℝ) {f : Fin m → α} {g : Fin m → β}
    (h : ∀ i j, f i = f j ↔ g i = g j) : Hvar f p = Hvar g p := by
  simp only [by_fiber,h]

lemma const_H (p : Fin m → ℝ) (a : α) :
    Hvar (fun _ => a) p = 0 := by
  rw [by_fiber]
  by_cases h : mass p = 0
  · simp [h]
  simp only [↓reduceIte, ← show mass p = ∑ i, p i from rfl, div_self h,lg_one,mul_zero,sum_const_zero]

def dep (p : Fin m → ℝ) := (∑ i, Hvar (fun s => X s i) p) - Hvar X p

def loss (p : Fin m → ℝ) (i : Fin d) := Hvar X p - Hvar (erase X i) p

lemma padded_tc (t : ℕ) (p : Fin m → ℝ) :
    tc (push (pad X t) p) = dep X p := by
  have h (j : Fin (d+t)) : H (marg (push (pad X t) p) j) = Hvar (fun s => pad X t s j) p :=
    Hvar_push_source (pad X t) (coordinateView j) p
  have he : H (push (pad X t) p) = Hvar X p := same_H p (pad_eq X t)
  simp only [tc,h,he,Fin.sum_univ_add,pad_active,pad_constant,const_H,sum_const_zero,add_zero,dep]

lemma padded_loss (t : ℕ) (p : Fin m → ℝ) (i : Fin d) :
    missing (push (pad X t) p) (dropOne (Fin.castAdd t i)) = loss X p i := by
  rw [missing,Hvar_push_source]
  exact congrArg₂ (· - ·) (same_H p (pad_eq X t))
    (same_H p (by simp only [Function.comp_def,rest_active,pad_eq,implies_true]))

lemma padded_zero (t : ℕ) (p : Fin m → ℝ) (i : Fin t) :
    missing (push (pad X t) p) (dropOne (Fin.natAdd d i)) = 0 := by
  rw [missing,Hvar_push_source]
  simp only [Function.comp_def,rest_constant,Hvar,sub_self]

lemma padded_recovery (t : ℕ) (p : Fin m → ℝ) (f : Fin m → β) (i : Fin d) :
    condH f (rest (dropOne (Fin.castAdd t i)) ∘ pad X t) p = condH f (erase X i) p := by
  unfold condH
  apply congrArg₂ (· - ·) <;> apply same_H <;>
    simp only [Function.comp_def,rest_active,Prod.mk.injEq,pad_eq,implies_true]

end
end Solution.FiniteLaw
