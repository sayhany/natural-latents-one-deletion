import Solution.FiniteLaw.Padding

/-!
# The cell of one distinguished word

Retain the total correlation inside that cell, weighted by its mass.
Every deletion must also allow recovery of the indicator of membership
in the cell. Both quantities depend only on the subset of rows in the
cell, even if the code alphabet is large.
-/

namespace Solution.FiniteLaw
open stoch_to_det Signals FiniteInfo Finset
noncomputable section

variable {d n m : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma tc_scale {p : Cube n → ℝ} (hp : IsFinMeas p) {c : ℝ} (hc : 0 ≤ c) :
    tc (fun x => c * p x) = c * tc p := by
  simp only [tc,marg,push_smul,H_smul hp hc,H_smul (isFinMeas_push hp) hc,← mul_sum,mul_sub]

lemma one_cell {p : Cube n → ℝ} (hp : IsPMF p) (g : Cube n → β) (b : β) :
    tc (fun x => if g x = b then p x else 0) ≤
      nCondTC (fun i => coordinateView (alpha := Bit) i) p g := by
  let V := NLatent.ofFunction hp g
  have he (x : Cube n) : V.prior b * V.comp b x = if g x = b then p x else 0 := by
    change (NLatent.ofFunction hp g).joint (b,x) = _
    rw [NLatent.ofFunction_joint_eq_push]
    change push (fun z => (g z,z)) p (b,x) = _
    rw [push,sum_filter,sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    simp
  simp_rw [← he]
  rw [tc_scale (V.comp_isPMF b).isFinMeas (V.prior_isPMF.nonneg b),hard_tc hp g]
  exact single_le_sum (f := fun a => V.prior a * tc (V.comp a))
    (fun a _ => mul_nonneg (V.prior_isPMF.nonneg a) (tc_nonneg (V.comp_isPMF a))) (mem_univ b)

lemma coarsen {p : Fin m → ℝ} (hp : IsPMF p) (g : Fin m → β) (h : Fin m → α)
    (f : β → Bool) : condH (f ∘ g) h p ≤ condH g h p := by
  have ha := condMI_le_condH_left hp g (f ∘ g) h
  rw [condMI_comm hp,condMI_eq_condH_sub_pair hp,
    condH_function_of_condition_zero hp (f ∘ g) (fun w => (g w,h w))
      (fun z => f z.1) (fun _ => rfl),sub_zero] at ha
  exact ha

def part (p : Fin m → ℝ) (f : Fin m → Bool) (i : Fin m) := if f i then p i else 0

variable (X : Words d m) (t : ℕ) (p : Fin m → ℝ)

def charge (f : Fin m → Bool) (i : Fin d) :=
  dep X (part p f) + condH f (erase X i) p

omit [Fintype β] in
lemma restrict_push (g : Cube (d+t) → β) (b : β) :
    (fun x => if g x = b then push (pad X t) p x else 0) =
      push (pad X t) (part p ((fun v => decide (v=b)) ∘ (g ∘ pad X t))) := by
  funext x
  rw [push,push]
  by_cases h : g x = b
  · rw [if_pos h]
    apply sum_congr rfl
    intro i hi
    simp [part,(mem_filter.mp hi).2,h]
  rw [if_neg h]
  symm
  apply sum_eq_zero
  intro i hi
  simp [part,(mem_filter.mp hi).2,h]

variable [Nonempty (DeletionSet (d+t) 1)]

theorem by_anchor (hp : IsPMF p) (a : Fin m) {l : ℝ}
    (h : ∀ f : Fin m → Bool, f a = true → ∃ i, l ≤ charge X p f i) :
    l ≤ deletionMaxT (m := 1) (push (pad X t) p) := by
  have hh := isPMF_push (f := pad X t) hp
  rw [deletionMaxT,dif_pos hh]
  apply le_ciInf
  intro g
  let b := g (pad X t a)
  let q := fun v => decide (v = b)
  let f := q ∘ g ∘ pad X t
  obtain ⟨i,hi⟩ := h f (by simp [f,q,b])
  have ht := one_cell hh g b
  rw [restrict_push,padded_tc] at ht
  apply hi.trans
  rw [deletionMaxHardScore,charge]
  apply add_le_add ht
  apply le_trans _ (le_sup' (fun D => condH g (rest D) (push (pad X t) p))
    (mem_univ (dropOne (Fin.castAdd t i))))
  rw [condH_push_source,← padded_recovery X t]
  exact coarsen hp _ _ q

end
end Solution.FiniteLaw
