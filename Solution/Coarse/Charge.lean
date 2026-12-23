import Solution.Recovery
import Solution.Compress
import Solution.Olson.Ledger

/-!
# Fixing the two random seeds

Every code entropy has a positive sign. First average over a table
of posterior draws, then over a calibrated family of pair labels.
In each step concavity bounds the mean of the coordinate entropies
by the corresponding sum for the averaged law.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset Solution.Compress
noncomputable section

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] {p : Source n α → ℝ}

section Average

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

def marginalCost (m : Ω → ℝ) (X : Ω → Source n α) (G : Ω → β) :=
  ∑ i, condH (fun w => X w i) G m

lemma marginal_push [DecidableEq Ω] {Γ : Type} [Fintype Γ] (m : Γ → ℝ) (k : Γ → Ω)
    (X : Ω → Source n α) (G : Ω → β) :
    marginalCost (push k m) X G = marginalCost m (X ∘ k) (G ∘ k) := by
  simp only [marginalCost,condH_push_source,Function.comp_def]

lemma marginal_average {r : ι → ℝ} {m : Ω → ℝ} (hr : IsPMF r) (hm : IsPMF m)
    (X : Ω → Source n α) (g : ι → Ω → β) :
    (∑ e, r e * marginalCost m X (g e)) ≤
      marginalCost (independent r m) (fun u => X u.2) (fun u => g u.1 u.2) := by
  have hs := sum_le_sum (s := univ) fun (i : Fin n) _ => average_cond hr hm (fun _ w => X w i) g
  rw [sum_comm] at hs
  simp only [← mul_sum] at hs
  exact hs

end Average

variable [Inhabited α] [Nonempty (DeletionSet n 1)]

lemma deterministic_cost (hp : IsPMF p) (V : NLatent p) (g : Source n α → β) :
    deletionMaxT (m := 1) p ≤ worst V - Hvar id p +
      marginalCost p id g + Hvar g p + extra V g := by
  have hm := sup'_le univ_nonempty (fun D => condH g (survivorBlockView D) p)
    (fun D _ => hard_recovery_charge V g D)
  have he : condH id g p = Hvar id p - Hvar g p := by
    have ht := Hvar_eq_of_leftInverse hp id (fun x => (x,g x)) Prod.fst (fun _ => rfl)
    exact congrArg (· - Hvar g p) ht
  apply (any_code hp g).trans
  change marginalCost p id g - condH id g p +
    univ.sup' univ_nonempty (fun D => condH g (survivorBlockView D) p) ≤ _
  linarith only [he,hm]

def pairCost {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
    (m : Ω × ι → ℝ) (q : Ω × ι → β) := condH q Prod.fst m + condH q Prod.snd m

lemma fixed_cost (hp : IsPMF p) (V : NLatent p)
    (q : Source n α × V.ι → β) :
    deletionMaxT (m := 1) p ≤ worst V - condH Prod.snd Prod.fst V.joint + V.replicaDefect +
      marginalCost V.posteriorPairLaw Prod.fst q + 2*pairCost V.posteriorPairLaw q := by
  let g (e : Table V) (x : Source n α) := q (x,e x)
  let G (e : Table V) (w : V.ι × Source n α) := g e w.2
  have ht (e : Table V) : deletionMaxT (m := 1) p ≤ worst V - Hvar id p +
      marginalCost V.joint Prod.snd (G e) + Hvar (G e) V.joint + extra V (g e) := by
    have he := deterministic_cost hp V (g e)
    have hr := marginal_push V.joint Prod.snd id (g e)
    have hv := Hvar_push_source Prod.snd (g e) V.joint
    rw [V.push_snd_joint] at hr hv
    rw [hr,hv] at he
    exact he
  have hlaw : push (fun u : Table V × V.ι × Source n α => (u.2.2,u.1 u.2.2))
      (independent (seeds V) V.joint) = V.posteriorPairLaw := by
    rw [V.posteriorPairLaw_eq_replica_push,← sampled,push_push]
    rfl
  have h₁ : (∑ e, seeds V e*marginalCost V.joint Prod.snd (G e)) ≤
      marginalCost V.posteriorPairLaw Prod.fst q := by
    rw [← hlaw,marginal_push]
    exact marginal_average (seeds_pmf V) V.joint_isPMF Prod.snd G
  have h₂ : (∑ e, seeds V e*Hvar (G e) V.joint) ≤ Hvar q V.posteriorPairLaw := by
    rw [← hlaw,Hvar_push_source]
    exact average_entropy (seeds_pmf V) V.joint_isPMF G
  have h₃ : (∑ e, seeds V e*extra V (g e)) ≤ labelEntropy V q := by
    rw [labelEntropy,← sampled,condH_push_source]
    exact average_cond (seeds_pmf V) V.joint_isPMF G (fun _ => Prod.fst)
  have h₄ := pair_entropy V.posteriorPairLaw_isPMF Prod.fst Prod.snd q
  have hv : Hvar Prod.fst V.posteriorPairLaw = Hvar id p := by
    rw [NLatent.posteriorPairLaw,Hvar_push_source]
    have hh := Hvar_push_source Prod.snd id V.joint
    rw [V.push_snd_joint] at hh
    exact hh.symm
  have hx : condH Prod.fst Prod.snd V.posteriorPairLaw = condH Prod.snd Prod.fst V.joint := by
    rw [NLatent.posteriorPairLaw,condH_push_source]
    rfl
  rw [hv,hx] at h₄
  have hs := sum_le_sum (s := univ) fun e _ =>
    mul_le_mul_of_nonneg_left (ht e) ((seeds_pmf V).nonneg e)
  simp only [mul_add,sum_add_distrib,← sum_mul,show ∑ e, seeds V e = 1 from
    (seeds_pmf V).total,one_mul] at hs
  unfold pairCost
  linarith only [hs,h₁,h₂,h₃,h₄,label_le V q]

open Olson

def meanCost {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
    {m : Ω × ι → ℝ} {L : Latent m} (F : CalibratedSeededFamily L) :=
  ∑ q, F.seedLaw q * pairCost m q

lemma mean_nats {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
    {m : Ω × ι → ℝ} {L : Latent m} (F : CalibratedSeededFamily L) :
    nats (meanCost F) = seedEntropy F := by
  simp only [seedEntropy,meanCost,pairCost,nats,condHNat,mul_sum,
    mul_left_comm (F.seedLaw _) (Real.log 2),mul_add]

lemma seeded_cost (hp : IsPMF p) (V : NLatent p) (L : Latent V.posteriorPairLaw)
    (F : CalibratedSeededFamily L) :
    deletionMaxT (m := 1) p ≤ worst V - condH Prod.snd Prod.fst V.joint + V.replicaDefect +
      marginalCost L.joint (fun w => w.2.1) Prod.fst + 2*meanCost F := by
  have ht : (∑ q, F.seedLaw q*marginalCost V.posteriorPairLaw Prod.fst q) ≤
      marginalCost L.joint (fun w => w.2.1) Prod.fst := by
    rw [← ledger_calibrated_graph V.posteriorPairLaw_isPMF L F,marginal_push]
    exact marginal_average F.seed_isPMF V.posteriorPairLaw_isPMF Prod.fst id
  have hs := sum_le_sum (s := univ) fun q _ =>
    mul_le_mul_of_nonneg_left (fixed_cost hp V q) (F.seed_isPMF.nonneg q)
  simp only [mul_add,mul_left_comm (F.seedLaw _) 2,sum_add_distrib,← sum_mul,← mul_sum,
    show ∑ e, F.seedLaw e = 1 from F.seed_isPMF.total,one_mul] at hs
  unfold meanCost
  linarith only [ht,hs]

end
end Solution.Replicas
