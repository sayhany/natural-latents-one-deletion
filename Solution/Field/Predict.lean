import Solution.Hard
import Solution.Divergence

/-!
# Predicting a finite latent

The conditional entropy of the latent given the survivors is bounded
above by the log loss of any predictor that uses only those survivors.
For the full observations we know the exact posterior. Their difference
is bounded by the divergence between the posterior and the prediction.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real Divergence
noncomputable section

section General

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {p : Ω → ℝ}

def proposal (p : Ω → ℝ) (Z : Ω → B) (f : B → A → ℝ) (w : A × B) :=
  push Z p w.2 * f w.2 w.1

omit [DecidableEq A] in
lemma proposal_pmf (hp : IsPMF p) (Z : Ω → B) {f : B → A → ℝ} (hf : ∀ b, IsPMF (f b)) :
    IsPMF (proposal p Z f) := by
  refine ⟨fun w => mul_nonneg ((isPMF_push hp).nonneg _) ((hf w.2).nonneg _), ?_⟩
  simp only [mass, proposal, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [← mul_sum, fun b => one (hf b), mul_one, one (isPMF_push hp)]

lemma proposal_loss (hp : IsPMF p) (X : Ω → A) (Z : Ω → B)
    (f : B → A → ℝ) (hf : ∀ b a, 0 < f b a) :
    divg (push (fun w => (X w, Z w)) p) (proposal p Z f) =
      -(log 2) * condH X Z p - ∑ w, p w * log (f (Z w) (X w)) := by
  have hi (w : Ω) : p w * log (proposal p Z f (X w, Z w)) =
      p w * log (push Z p (Z w)) + p w * log (f (Z w) (X w)) := by
    by_cases hz : p w = 0
    · simp [hz]
    have he : p w ≤ push Z p (Z w) :=
      single_le_sum (fun i _ => hp.nonneg i) (mem_filter.mpr ⟨mem_univ _, rfl⟩ : w ∈ univ.filter (fun x => Z x = Z w))
    rw [proposal, log_mul ((hp.nonneg w).lt_of_ne (Ne.symm hz) |>.trans_le he).ne'
      (hf _ _).ne', mul_add]
  rw [divg_entropy (isPMF_push hp), sum_push_mul _ _ (fun z => log (proposal p Z f z))]
  simp only [hi, sum_add_distrib]
  have hh := entropy_log (isPMF_push (f := Z) hp)
  rw [sum_push_mul Z _ (fun b => log (push Z p b))] at hh
  unfold condH Hvar
  linarith only [hh]

lemma predict (hp : IsPMF p) (X : Ω → A) (Z : Ω → B)
    {f : B → A → ℝ} (hf : ∀ b, IsPMF (f b)) (hf' : ∀ b a, 0 < f b a) :
    log 2 * condH X Z p ≤ -(∑ w, p w * log (f (Z w) (X w))) := by
  have hs : AbsCont (push (fun w => (X w, Z w)) p) (proposal p Z f) := by
    rintro ⟨a,b⟩ h
    have he : push Z p b = 0 := (mul_eq_zero.mp h).resolve_right (hf' b a).ne'
    rw [push]
    apply sum_eq_zero
    intro w hw
    have ht := congrArg Prod.snd (mem_filter.mp hw).2
    have hi : p w ≤ push Z p b :=
      single_le_sum (fun i _ => hp.nonneg i) (mem_filter.mpr ⟨mem_univ _, ht⟩ : w ∈ _)
    exact le_antisymm (hi.trans_eq he) (hp.nonneg _)
  have h := divg_nonneg (isPMF_push hp) (proposal_pmf hp Z hf) hs
  rw [proposal_loss hp X Z f hf'] at h
  linarith only [h]

end General

variable {n : ℕ} {p : Cube n → ℝ}

lemma predict_cost (V : NLatent p) (D : DeletionSet n 1)
    (f g : Cube n → V.ι → ℝ) (hf : ∀ x a, 0 < f x a)
    (hg : ∀ x, IsPMF (g x)) (hg' : ∀ x a, 0 < g x a)
    (h : ∀ a x, V.joint (a,x) = p x * f x a) :
    log 2 * condMI (fun w : V.ι × Cube n => w.1) (fun w => deletedBlockView D w.2)
        (fun w => rest D w.2) V.joint ≤
      ∑ x, p x * divg (f x) (g (rest D x)) := by
  let J := V.joint
  let A := fun w : V.ι × Cube n => w.1
  let X := fun w : V.ι × Cube n => w.2
  have hm : IsPMF J := V.joint_isPMF
  have hh := predict hm A (fun w => rest D (X w)) hg hg'
  have he : push (fun w => (A w, X w)) J = proposal J X f := by
    have hs : push X J = p := V.push_snd_joint
    ext ⟨a,x⟩
    rw [proposal, hs]
    change push (fun w => w) J (a,x) = _
    simp [push, J, sum_filter, h]
  have ht := proposal_loss hm A X f hf
  rw [he, show divg (proposal J X f) (proposal J X f) = 0 by simp [divg]] at ht
  let d := fun x : Cube n => (deletedBlockView D x, rest D x)
  have hrec : condH A (fun w => d (X w)) J = condH A X J :=
    FiniteInfo.condH_eq_of_mutual_recode_condition hm A X _ d (Function.invFun d)
      (fun _ => rfl) (fun _ => Function.leftInverse_invFun (deleted_survivor_injective D) _)
  have hi : ∑ x, p x * divg (f x) (g (rest D x)) =
      (∑ w, J w * log (f (X w) (A w))) - ∑ w, J w * log (g (rest D (X w)) (A w)) := by
    rw [← sum_sub_distrib, Fintype.sum_prod_type, sum_comm]
    simp only [J, X, A, divg, h, mul_sum, ← mul_assoc, mul_sub]
  change log 2 * condMI A (fun w => deletedBlockView D (X w)) (fun w => rest D (X w)) J ≤ _
  rw [condMI_eq_condH_sub_pair hm, hrec, hi]
  linarith only [ht, hh]

end
end Solution.Field
