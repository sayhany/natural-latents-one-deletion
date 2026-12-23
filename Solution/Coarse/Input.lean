import Solution.Coarse.Charge
import Solution.Coarse.Components

/-!
# Applying the contact bound to the posterior pair

Let U be a latent whose components are contacts. Conditional on U,
the empty prefix saves a fraction 1/(n+1) of the bound for
the sum of coordinate information terms.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset Solution.Compress
noncomputable section

open Olson

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {p : Source n α → ℝ}
  (V : NLatent p) (L : Latent V.posteriorPairLaw)

abbrev PairSpace := L.ι × Source n α × V.ι

def pairInfo := condMI (fun w => w.2.1) (fun w => w.2.2) Prod.fst L.joint

def sourceInfo := condMI Prod.fst (fun w => w.2.1) (fun w => w.2.2) L.joint

def latentInfo := condMI Prod.fst (fun w => w.2.2) (fun w => w.2.1) L.joint

lemma pair_cond {β : Type} [Fintype β] [DecidableEq β] (f : Source n α → β) :
    condH (fun w => f w.2.1) (fun w => w.2.2) L.joint =
      condH (fun w => f w.2) Prod.fst V.joint := by
  have h : push Prod.snd L.joint = V.posteriorPairLaw := by
    funext z
    rw [push,sum_filter,Fintype.sum_prod_type]
    simpa [Latent.joint] using L.mixture z
  have hi := condH_push_source Prod.snd (fun w => f w.1) Prod.snd L.joint
  rw [h] at hi
  have ht := condH_push_source (fun w => (w.2,w.1)) (fun w => f w.1) Prod.snd V.joint
  change condH (fun w => f w.1) Prod.snd V.posteriorPairLaw =
    condH (fun w => f w.2) Prod.fst V.joint at ht
  exact hi.symm.trans ht

lemma input_bound [Inhabited α] (hc : ContactComponents L) :
    ((n:ℝ)+1)*(marginalCost L.joint (fun w => w.2.1) Prod.fst -
      condH Prod.snd Prod.fst V.joint) ≤
      (2*n+1)*conditionalTC V + n*(2*pairInfo V L + sourceInfo V L) := by
  let X := fun w : PairSpace V L => w.2.1
  let A := fun w : PairSpace V L => w.2.2
  let G := fun w : PairSpace V L => w.1
  have hm := L.joint_isPMF
  have hi (i : Fin n) : condH (fun w => X w i) (fun w => (A w,G w)) L.joint ≤
      condH (fun w => w.2 i) Prod.fst V.joint :=
    (less_info hm (fun w => X w i) (fun w => (A w,G w)) Prod.fst).trans_eq
      (pair_cond V L (fun x => x i))
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  have h₁ : pairInfo V L = condH X G L.joint - condH X (fun w => (A w,G w)) L.joint :=
    condMI_eq_condH_sub_pair hm X A G
  have h₂ : condMI G X A L.joint = condH Prod.snd Prod.fst V.joint -
      condH X (fun w => (A w,G w)) L.joint := by
    have he : condH X A L.joint = condH Prod.snd Prod.fst V.joint := pair_cond V L id
    have hh : condH X (fun w => (G w,A w)) L.joint = condH X (fun w => (A w,G w)) L.joint :=
      condH_equiv_cond hm X (fun w => (A w,G w)) (Equiv.prodComm _ _)
    rw [condMI_comm hm,condMI_eq_condH_sub_pair hm,he,hh]
  have ht := component_bound L hc
  have h' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(n:ℝ)+1 by positivity)
  unfold marginalCost conditionalTC sourceInfo
  dsimp only [G,A,X] at *
  linarith only [h',congrArg ((n:ℝ)*·) h₁,congrArg ((n:ℝ)*·) h₂,ht]

variable [Inhabited α] [Nonempty (DeletionSet n 1)] (F : CalibratedSeededFamily L)

theorem contact_bound (hp : IsPMF p) (hc : ContactComponents L) :
    ((n:ℝ)+1)*(deletionMaxT (m := 1) p -
      (2*conditionalTC V + worst V + V.replicaDefect)) ≤
      n*(2*pairInfo V L + sourceInfo V L) + (n+1)*2*meanCost F := by
  have h := mul_le_mul_of_nonneg_left (seeded_cost hp V L F) (show 0 ≤ (n:ℝ)+1 by positivity)
  have ht : 0 ≤ conditionalTC V := V.deletionConditionalTC_nonneg
  linarith only [h,input_bound V L hc,ht]

end
end Solution.Replicas
