import Solution.Coarse.Prefix

/-!
# Total correlation inside contacts

Average the one-step information inequality over the components
of a pair latent. The chain rule then controls every coordinate
entropy simultaneously. Keep the slack at the empty prefix and
let each coordinate take the first position once.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset
noncomputable section

variable {X A B C : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

section Mixture

variable {p : X × A → ℝ} (L : Latent p)

lemma by_component (f : X × A → B) :
    condH (fun z => f z.2) Prod.fst L.joint = ∑ i, L.prior i * Hvar f (L.comp i) := by
  rw [condH_eq_sum_H_fibers L.joint_isPMF]
  refine sum_congr rfl fun i _ => ?_
  have he : push (fun z => f z.2) (fun z => if z.1 = i then L.joint z else 0) =
      fun b => L.prior i * push f (L.comp i) b := by
    rw [← push_smul]
    funext b
    simp only [push,sum_filter,Latent.joint]
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro z _
    by_cases hz : f z = b <;> simp [hz]
  rw [he,H_smul (isPMF_push (L.comp_isPMF _)).nonneg (L.prior_isPMF.nonneg i)]
  rfl

lemma within_component (f : X × A → B) (g : X × A → C) :
    condH (fun z => f z.2) (fun z => (g z.2,z.1)) L.joint =
      ∑ i, L.prior i * condH f g (L.comp i) := by
  have he := by_component L (fun z => (f z,g z))
  have hg := by_component L g
  have hh := Hvar_equiv L.joint_isPMF (fun z => ((f z.2,g z.2),z.1)) (Equiv.prodAssoc _ _ _)
  change Hvar (fun z => (f z.2,g z.2,z.1)) L.joint =
    Hvar (fun z => ((f z.2,g z.2),z.1)) L.joint at hh
  simp only [condH,mul_sub,sum_sub_distrib] at he hg ⊢
  linarith only [he,hg,hh]

def ContactComponents :=
  ∃ w, Feasible (support p) w ∧ ∀ i, IsContact (support p) w (L.comp i)

lemma contact_step (hc : ContactComponents L) (f : X → B) (Y : X × A → C) :
    condH (fun z => Y z.2) Prod.fst L.joint ≤
      2*condH (fun z => Y z.2) (fun z => (f z.2.1,z.1)) L.joint +
      2*condH (fun z => Y z.2) (fun z => (z.2.2,z.1)) L.joint -
      3*condH (fun z => Y z.2) (fun z => ((f z.2.1,z.2.2),z.1)) L.joint := by
  obtain ⟨w,hw,hq⟩ := hc
  have he := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (contact_information hw (hq i) f Y) (L.prior_isPMF.nonneg i)
  simp only [mul_sub,mul_add,mul_left_comm (L.prior _) 2,mul_left_comm (L.prior _) 3,
    sum_sub_distrib,sum_add_distrib,← mul_sum] at he
  rw [← by_component L Y,← within_component L Y (f ∘ Prod.fst),
    ← within_component L Y Prod.snd,← within_component L Y (jointView f)] at he
  exact he

end Mixture

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  {p : Word n α × A → ℝ} (L : Latent p)

lemma empty_history {Ω Γ : Type} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    {q : Ω → ℝ} (hq : IsPMF q) (X : Ω → Word n α) (G : Ω → Γ)
    (i : Fin n) (hi : i.val = 0) :
    condH (fun z => X z i) (fun z => (history i.val (X z),G z)) q =
      condH (fun z => X z i) G q := by
  apply condH_eq_of_mutual_recode_condition hq _ _ _
    (fun g => (fun _ => default,g)) Prod.snd _ (fun _ => rfl)
  intro w
  have hf : history 0 (X w) = fun _ => default := by funext i; simp [history]
  rw [hi,hf]

/-- Keep the slack at step zero in any ordering of the coordinates. -/
lemma ordered_bound (hc : ContactComponents L) (o : Fin n) (ho : o.val = 0)
    (f : Word n α → Word n α) :
    let X := fun z : L.ι × Word n α × A => f z.2.1
    let G := fun z : L.ι × Word n α × A => (z.2.2,z.1)
    (∑ i, condH (fun z => X z i) Prod.fst L.joint) +
      (condH (fun z => X z o) Prod.fst L.joint - condH (fun z => X z o) G L.joint) ≤
      2*condH X Prod.fst L.joint +
      2*(∑ i, condH (fun z => X z i) G L.joint) - 3*condH X G L.joint := by
  intro X G
  let loss (i : Fin n) := condH (fun z => X z i) Prod.fst L.joint -
    condH (fun z => X z i) G L.joint
  have hi (i : Fin n) :
      condH (fun z => X z i) Prod.fst L.joint + (if i = o then loss i else 0) ≤
      2*condH (fun z => X z i) (fun z => (history i.val (X z),z.1)) L.joint +
      2*condH (fun z => X z i) G L.joint -
      3*condH (fun z => X z i) (fun z => (history i.val (X z),G z)) L.joint := by
    by_cases h : i = o
    · rw [if_pos h,empty_history L.joint_isPMF X Prod.fst i (by rw [h,ho]),
        empty_history L.joint_isPMF X G i (by rw [h,ho])]
      unfold loss
      exact le_of_eq (by ring)
    rw [if_neg h,add_zero]
    have he := contact_step L hc (fun x => history i.val (f x)) (fun y => f y.1 i)
    have hh := condH_equiv_cond L.joint_isPMF (fun z => X z i)
      (fun z => ((history i.val (X z),z.2.2),z.1)) (Equiv.prodAssoc _ _ _)
    rw [← show _ = condH (fun z => X z i) (fun z => (history i.val (X z),G z)) L.joint
      from hh.symm]
    exact he
  have hs := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,history_sum L.joint_isPMF X Prod.fst,
    history_sum L.joint_isPMF X G] at hs
  exact hs

omit [Inhabited α] in
lemma reindex_marginals {Ω Γ : Type} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    (q : Ω → ℝ) (X : Ω → Word n α) (f : Ω → Γ) (e : Equiv.Perm (Fin n)) :
    (∑ i, condH (fun z => X z (e i)) f q) = ∑ i, condH (fun z => X z i) f q := by
  exact Equiv.sum_comp e (fun i => condH (fun z => X z i) f q)

omit [Inhabited α] in
lemma reindex_word {Ω Γ : Type} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    {q : Ω → ℝ} (hq : IsPMF q) (X : Ω → Word n α) (f : Ω → Γ) (e : Equiv.Perm (Fin n)) :
    condH (fun z i => X z (e i)) f q = condH X f q := by
  apply condH_comp_left_eq_of_injective hq X f (fun x i => x (e i))
  intro x y h
  funext k
  obtain ⟨i,rfl⟩ := e.surjective k
  exact congrFun h i

lemma perm_bound (hc : ContactComponents L) (o : Fin n) (ho : o.val = 0)
    (e : Equiv.Perm (Fin n)) :
    (∑ i, condH (fun z => z.2.1 i) Prod.fst L.joint) +
      (condH (fun z => z.2.1 (e o)) Prod.fst L.joint -
        condH (fun z => z.2.1 (e o)) (fun z => (z.2.2,z.1)) L.joint) ≤
      2*condH (fun z => z.2.1) Prod.fst L.joint +
      2*(∑ i, condH (fun z => z.2.1 i) (fun z => (z.2.2,z.1)) L.joint) -
      3*condH (fun z => z.2.1) (fun z => (z.2.2,z.1)) L.joint := by
  let X := fun z : L.ι × Word n α × A => z.2.1
  let G := fun z : L.ι × Word n α × A => (z.2.2,z.1)
  rw [← reindex_marginals L.joint X Prod.fst e,← reindex_marginals L.joint X G e,
    ← reindex_word L.joint_isPMF X Prod.fst e,← reindex_word L.joint_isPMF X G e]
  exact ordered_bound L hc o ho (fun x i => x (e i))

lemma first_bound (hc : ContactComponents L) (j : Fin n) :
    (∑ i, condH (fun z => z.2.1 i) Prod.fst L.joint) +
      (condH (fun z => z.2.1 j) Prod.fst L.joint -
        condH (fun z => z.2.1 j) (fun z => (z.2.2,z.1)) L.joint) ≤
      2*condH (fun z => z.2.1) Prod.fst L.joint +
      2*(∑ i, condH (fun z => z.2.1 i) (fun z => (z.2.2,z.1)) L.joint) -
      3*condH (fun z => z.2.1) (fun z => (z.2.2,z.1)) L.joint := by
  let o : Fin n := ⟨0,Nat.zero_lt_of_lt j.isLt⟩
  have hs := perm_bound L hc o rfl (Equiv.swap o j)
  rw [Equiv.swap_apply_left] at hs
  exact hs

theorem component_bound (hc : ContactComponents L) :
    ((n:ℝ)+1)*(∑ i, condH (fun z => z.2.1 i) Prod.fst L.joint) ≤
      2*n*condH (fun z => z.2.1) Prod.fst L.joint +
      (2*n+1)*(∑ i, condH (fun z => z.2.1 i) (fun z => (z.2.2,z.1)) L.joint) -
      3*n*condH (fun z => z.2.1) (fun z => (z.2.2,z.1)) L.joint := by
  have hs := sum_le_sum (s := univ) (fun i _ => first_bound L hc i)
  rw [sum_add_distrib,sum_const,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at hs
  linarith only [hs]

end
end Solution.Replicas
