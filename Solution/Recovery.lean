import Solution.Replica
import Solution.Coarse.Information

/-!
# Charging a deterministic code

The recovery entropy at each deletion is bounded by the stochastic
recovery cost plus the entropy of the code given the latent.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset
noncomputable section

section Processing

variable {Ω α β γ δ : Type} [Fintype Ω]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {m : Ω → ℝ}

lemma process (hm : IsPMF m) (A : Ω → α) (X : Ω → β) (Z : Ω → γ) (f : β → δ) :
    condMI A (fun w => f (X w)) Z m ≤ condMI A X Z m := by
  have h := condMI_comp_right_eq_of_injective hm A X Z (fun x => (f x, x))
    (fun _ _ he => congrArg Prod.snd he)
  rw [condMI_pair_right hm] at h
  exact (le_add_of_nonneg_right (condMI_nonneg hm A X (fun w => (Z w, f (X w))))).trans h.le

lemma recover (hm : IsPMF m) (A : Ω → α) (X : Ω → β) (Z : Ω → γ) (f : β → δ) :
    condH (fun w => f (X w)) Z m ≤ condMI A X Z m + condH (fun w => f (X w)) A m := by
  let G := fun w => f (X w)
  have h : condMI A G Z m ≤ condMI A X Z m := process hm A X Z f
  rw [condMI_comm hm, condMI_eq_condH_sub_pair hm] at h
  have ht : condH G (fun w => (A w, Z w)) m ≤ condH G A m :=
    (condH_equiv_cond hm G (fun w => (Z w, A w)) (Equiv.prodComm _ _)).le.trans
      (condH_pair_condition_le hm G Z A)
  change condH G Z m ≤ _ + condH G A m
  linarith

end Processing

variable {n : ℕ} {α δ : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  [Fintype δ] [DecidableEq δ] {p : Source n α → ℝ}

def extra (V : NLatent p) (code : Source n α → δ) :=
  condH (fun w => code w.2) Prod.fst V.joint

lemma cond_lift (V : NLatent p) {β : Type} [Fintype β] [DecidableEq β]
    (f : Source n α → β) (g : Source n α → δ) :
    condH (fun w : V.ι × Source n α => f w.2) (fun w => g w.2) V.joint = condH f g p := by
  have h := condH_push_source Prod.snd f g V.joint
  rw [V.push_snd_joint] at h
  exact h.symm

variable [Nonempty (DeletionSet n 1)]

lemma hard_recovery_charge (V : NLatent p) (code : Source n α → δ) (D : DeletionSet n 1) :
    condH code (survivorBlockView D) p ≤ worst V + extra V code := by
  rw [← cond_lift V]
  let S := fun w : V.ι × Source n α => survivorBlockView D w.2
  apply (recover V.joint_isPMF Prod.fst Prod.snd S code).trans
  apply add_le_add_left
  have h : condMI Prod.fst Prod.snd S V.joint = cost V D := by
    let f := fun x : Source n α => (deletedBlockView D x, survivorBlockView D x)
    have hf : Function.Injective f := deleted_survivor_injective D
    unfold cost
    rw [condMI_eq_condH_sub_pair V.joint_isPMF, condMI_eq_condH_sub_pair V.joint_isPMF]
    have h₁ := condH_eq_of_mutual_recode_condition V.joint_isPMF Prod.fst Prod.snd
      (fun w => (w.2, S w)) (fun x => (x, survivorBlockView D x)) Prod.fst
      (fun _ => rfl) (fun _ => rfl)
    have h₂ := condH_eq_of_mutual_recode_condition V.joint_isPMF Prod.fst Prod.snd
      (fun w => f w.2) f (Function.invFun f) (fun _ => rfl)
      (fun w => Function.leftInverse_invFun hf w.2)
    exact congrArg (fun z => condH Prod.fst S V.joint - z) (h₁.trans h₂.symm)
  exact h.le.trans (le_sup' (cost V) (mem_univ D))

/-- Reindex the attained image by representative source words. -/
lemma any_code (hp : IsPMF p) (code : Source n α → δ) :
    deletionMaxT (m := 1) p ≤ deletionMaxHardScore (m := 1) p code := by
  let e := Fintype.equivFin (Source n α)
  let enc := e ∘ Function.invFun code
  let dec := code ∘ e.symm
  let g := enc ∘ code
  have hdec (x : Source n α) : dec (g x) = code x := by
    simpa only [dec, g, enc, Function.comp_apply, Equiv.symm_apply_apply] using
      (Function.invFun_eq (f := code) (b := code x) ⟨x, rfl⟩)
  have hcond {β : Type} [Fintype β] [DecidableEq β] (f : Source n α → β) :
      condH f g p = condH f code p :=
    condH_eq_of_mutual_recode_condition hp f code g enc dec (fun _ => rfl) hdec
  apply (deletionMaxT_le_code (m := 1) hp g).trans_eq
  unfold deletionMaxHardScore nCondTC
  simp_rw [hcond]
  congr 1
  apply sup'_congr univ_nonempty rfl
  intro D _
  exact condH_eq_of_mutual_recode_left hp code g _ enc dec (fun _ => rfl) hdec

end
end Solution.Replicas
