import Solution.Coarse.InformationBound

/-!
# Entropy along the coordinate prefixes

Use a fixed vector type for all prefixes by padding with a default
value. At each step the padded prefix and the next coordinate together
encode precisely the next prefix. The entropy differences telescope.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset
noncomputable section

variable {n : ℕ} {α Ω Γ : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  [Fintype Ω] [Fintype Γ] [DecidableEq Γ] {p : Ω → ℝ}

abbrev Word (n : ℕ) (α : Type) := Fin n → α

def history (k : ℕ) (x : Word n α) : Word n α :=
  fun i => if i.val < k then x i else default

omit [Fintype α] [DecidableEq α] in
lemma history_next (i : Fin n) (x : Word n α) :
    Function.update (history i.val x) i (x i) = history (i.val+1) x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [history]
  rw [Function.update_of_ne hj]
  have he : j.val < i.val+1 ↔ j.val < i.val := by omega
  simp only [history,he]

lemma history_step (hp : IsPMF p) (X : Ω → Word n α) (G : Ω → Γ) (i : Fin n) :
    condH (fun w => X w i) (fun w => (history i.val (X w),G w)) p =
      Hvar (fun w => (history (i.val+1) (X w),G w)) p -
      Hvar (fun w => (history i.val (X w),G w)) p := by
  have he := Hvar_eq_of_mutual_recode hp
    (fun w => (X w i,history i.val (X w),G w))
    (fun w => (history (i.val+1) (X w),G w))
    (fun z => (Function.update z.2.1 i z.1,z.2.2))
    (fun z => (z.1 i,history i.val z.1,z.2))
    (fun w => by rw [history_next]) (fun w => by
      have ht : history i.val (history (i.val+1) (X w)) = history i.val (X w) := by
        funext j
        simp only [history]
        split
        next h => exact if_pos (by omega)
        rfl
      simp only [ht,show history (i.val+1) (X w) i = X w i by simp [history]])
  rw [he]
  rfl

lemma history_sum (hp : IsPMF p) (X : Ω → Word n α) (G : Ω → Γ) :
    ∑ i : Fin n, condH (fun w => X w i) (fun w => (history i.val (X w),G w)) p =
      condH X G p := by
  let F (k : ℕ) := Hvar (fun w => (history k (X w),G w)) p
  have h₀ : F 0 = Hvar G p := by
    apply Hvar_eq_of_mutual_recode hp G _ (fun z => (fun _ => default,z)) Prod.snd
    · intro w
      have h : history 0 (X w) = fun _ => default := by funext i; simp [history]
      rw [h]
    exact fun _ => rfl
  have hn : F n = Hvar (fun w => (X w,G w)) p := by
    have ht (x : Word n α) : history n x = x := by funext i; simp [history,i.isLt]
    simp only [F,ht]
  simp_rw [history_step hp X G]
  change ∑ i : Fin n, (F (i.val+1) - F i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1)-F i),sum_range_sub,hn,h₀]
  rfl

end
end Solution.Replicas
