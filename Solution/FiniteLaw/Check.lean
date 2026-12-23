import Solution.FiniteLaw.Scale

/-!
# A finite test for the gap

For m+1 rows, enumerate all masks with the first row included. Each
mask can use a different deletion. The stochastic columns must
pass the bound on every site, including any extra constant sites.
-/

namespace Solution.FiniteLaw
open stoch_to_det Finset Signals

def prepend {m : ℕ} (b : Bool) (f : Fin m → Bool) : Fin (m+1) → Bool :=
  Fin.cons (α := fun _ => Bool) b f

def masks : (m : ℕ) → List (Fin m → Bool)
  | 0 => [fun _ => false]
  | m+1 => (masks m).flatMap fun f => [prepend true f, prepend false f]

lemma all_masks {m : ℕ} (f : Fin m → Bool) : f ∈ masks m := by
  induction m with
  | zero =>
    rw [masks,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    rw [masks,List.mem_flatMap]
    refine ⟨Fin.tail f,ih _,?_⟩
    have he : f = prepend (f 0) (Fin.tail f) := (Fin.cons_self_tail f).symm
    cases h : f 0 <;> rw [h] at he <;> simp [he.symm]

variable {d m k : ℕ} (X : Words d (m+1)) (q : Fin k → Counts (m+1))

def checkMask (l : ℕ) (v : Fin m → Bool) : Bool :=
  (List.finRange d).any fun i =>
    covers (hardBox X (combine q) (prepend true v) i) l

def hardOK (l : ℕ) := (masks m).all (checkMask X q l)

def softOK (u : ℕ) :=
  within (total fun j => depBox X (q j)) u &&
  (List.finRange d).all fun i => within (softBox X (combine q) q i) u

structure Verified (M l u : ℕ) : Prop where
  pos : 0 < M
  sum : size (combine q) = M
  positive : (List.finRange k).all fun j => decide (0 < size (q j))
  hard : hardOK X q l
  soft : softOK X q u

variable {M l u : ℕ}

theorem test_hard (h : hardOK X q l) (t : ℕ) [Nonempty (DeletionSet (d+t) 1)]
    (hp : IsPMF (unitLaw M (combine q))) :
    l / (M:ℝ) ≤ deletionMaxT (m := 1) (push (pad X t) (unitLaw M (combine q))) := by
  apply by_anchor _ _ _ hp 0
  intro f hf
  have hv := List.all_eq_true.mp h _ (all_masks (Fin.tail f))
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hv
  have hl := (hard_bound X (combine q) (prepend true (Fin.tail f)) i).lower hi
  have he : prepend true (Fin.tail f) = f := by
    rw [← hf]
    exact Fin.cons_self_tail f
  rw [he] at hl
  refine ⟨i,?_⟩
  rw [charge_unit,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem test_soft (h : softOK X q u) (t : ℕ) [Nonempty (DeletionSet (d+t) 1)]
    (hp : Split (unitLaw M (combine q)) (fun j => unitLaw M (q j))) :
    deletionMaxTau (m := 1) (push (pad X t) (unitLaw M (combine q))) ≤ u / (M:ℝ) := by
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp h
  rw [div_eq_inv_mul]
  apply columns_bound _ _ hp
  · simp only [dep_unit,← mul_sum]
    exact mul_le_mul_of_nonneg_left ((Bounds.sum fun j => dep_bound X (q j)).upper hb) (by positivity)
  intro i
  rw [soft_unit]
  exact mul_le_mul_of_nonneg_left ((soft_bound X (combine q) q i).upper
    (List.all_eq_true.mp hc i (List.mem_finRange i))) (by positivity)

theorem witness (h : Verified X q M l u) {n : ℕ} [Nonempty (DeletionSet n 1)] (hn : d ≤ n) :
    ∃ p : Cube n → ℝ, IsPMF p ∧ l / (M:ℝ) ≤ deletionMaxT (m := 1) p ∧
      deletionMaxTau (m := 1) p ≤ u / (M:ℝ) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hs := unit_split M q h.pos h.sum
    (fun j => of_decide_eq_true (List.all_eq_true.mp h.positive j (List.mem_finRange j)))
  exact ⟨_,isPMF_push hs.law,test_hard X q h.hard t hs.law,test_soft X q h.soft t hs⟩

end Solution.FiniteLaw
