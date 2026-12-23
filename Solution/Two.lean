import Solution.Recovery
import Solution.Pair

/-!
# From the two-variable sum score to the maximum over one deletion

A vector of length two and an ordered pair encode one another. The
hard maximum is bounded by the sum, while the sum of the two stochastic
recovery costs is at most twice the maximum.
-/

namespace Solution.Two
open stoch_to_det FiniteInfo Replicas Finset
noncomputable section

abbrev Vec (α : Type) := Fin 2 → α

variable {α : Type}

def readPair (x : Vec α) : α × α := (x 0,x 1)

section Mask
variable [Inhabited α]

def place (i : Fin 2) (a : α) : Vec α := fun j => if j = i then a else default

lemma place_inj (i : Fin 2) : Function.Injective (place (α := α) i) := by
  intro a b h
  simpa [place] using congrFun h i

lemma masked {i j : Fin 2} (h : i ≠ j) (x : Vec α) :
    maskDelete i x = place j (x j) := by
  funext l
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [maskDelete, place] at *

end Mask

variable [Fintype α] [DecidableEq α] {p : Vec α → ℝ}

lemma two_info {Ω β : Type} [Fintype Ω] [Fintype β] [DecidableEq β]
    {m : Ω → ℝ} (hm : IsPMF m) (X : Ω → Vec α) (g : Ω → β) :
    condMI (fun w => X w 0) (fun w => X w 1) g m =
      (∑ i, condH (fun w => X w i) g m) - condH X g m := by
  let u : Vec α × β → α × α × β := fun z => (z.1 0,z.1 1,z.2)
  let v : α × α × β → Vec α × β := fun z => (![z.1,z.2.1],z.2.2)
  have h : Function.LeftInverse v u := by
    intro z
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    rfl
  have he : Hvar (fun w => (X w 0, X w 1, g w)) m = Hvar (fun w => (X w,g w)) m :=
    Hvar_eq_of_leftInverse hm (fun w => (X w,g w)) u v h
  rw [Fin.sum_univ_two, condMI, he, condH, condH, condH]
  ring

abbrev paired (V : NLatent p) : Latent (push readPair p) where
  ι := V.ι
  fin := V.fin
  dec := V.dec
  prior := V.prior
  comp v := push readPair (V.comp v)
  prior_isPMF := V.prior_isPMF
  comp_isPMF v := isPMF_push (V.comp_isPMF v)
  mixture z := by
    simp only [push, mul_sum]
    rw [sum_comm]
    simp only [V.mixture]

lemma paired_joint (V : NLatent p) : (paired V).joint =
    push (fun w : V.ι × Vec α => (w.1,readPair w.2)) V.joint := by
  funext z
  change V.prior z.1 * push readPair (V.comp z.1) z.2 =
    push (fun w : V.ι × Vec α => (w.1,readPair w.2)) V.joint z
  rcases z with ⟨a,b⟩
  simp only [push, sum_filter, Fintype.sum_prod_type, Prod.mk.injEq, NLatent.joint]
  rw [sum_eq_single a]
  · simp [mul_sum]
  · intro j _ hj
    simp [hj]
  · simp

variable [Inhabited α] [Nonempty (DeletionSet 2 1)]

lemma one_charge (V : NLatent p) {i j : Fin 2} (h : i ≠ j) :
    condMI Prod.fst (fun w : V.ι × Vec α => w.2 i) (fun w => w.2 j) V.joint ≤ worst V := by
  have hc := coord_le V i
  simp_rw [masked h] at hc
  rwa [condMI_comp_cond_eq_of_injective V.joint_isPMF _ _ (fun w => w.2 j) _ (place_inj j)] at hc

lemma paired_score (V : NLatent p) :
    (paired V).score ≤ 2 * V.deletionMaxScore (m := 1) := by
  rw [Latent.score, paired_joint, condMI_push_source, condMI_push_source, condMI_push_source]
  change condMI (fun w : V.ι × Vec α => w.2 0) (fun w => w.2 1) Prod.fst V.joint +
    condMI Prod.fst (fun w : V.ι × Vec α => w.2 0) (fun w => w.2 1) V.joint +
    condMI Prod.fst (fun w : V.ι × Vec α => w.2 1) (fun w => w.2 0) V.joint ≤
    2 * (conditionalTC V + worst V)
  have he : condMI (fun w : V.ι × Vec α => w.2 0) (fun w => w.2 1) Prod.fst V.joint =
      conditionalTC V := two_info V.joint_isPMF Prod.snd Prod.fst
  linarith only [he, condMI_nonneg V.joint_isPMF (fun w => w.2 0) (fun w => w.2 1) Prod.fst,
    one_charge V zero_ne_one, one_charge V one_ne_zero]

lemma hard_pair (hp : IsPMF p) {β : Type} [Fintype β] [DecidableEq β] (g : α × α → β) :
    deletionMaxT (m := 1) p ≤ detScore (push readPair p) g := by
  let f := g ∘ readPair
  have h (D : DeletionSet 2 1) : condH f (survivorBlockView D) p ≤
      condH f (fun x => x 0) p + condH f (fun x => x 1) p := by
    obtain ⟨i, hi⟩ := card_eq_one.mp D.2
    have hd : survivorBlockView D = maskDelete (alpha := α) i := by
      funext x j
      by_cases hj : j = i <;> simp [maskDelete, survivorBlockView, maskOn, hi, hj]
    rw [hd]
    have hr (j : Fin 2) (hij : i ≠ j) :
        condH f (maskDelete i) p = condH f (fun x => x j) p := by
      apply condH_eq_of_mutual_recode_condition hp f _ _ (place j) (fun z => z j)
      · exact fun x => (masked hij x).symm
      intro x
      simp [masked hij, place]
    fin_cases i
    · rw [hr 1 (by decide)]
      exact le_add_of_nonneg_left (condH_nonneg hp _ _)
    · rw [hr 0 (by decide)]
      exact le_add_of_nonneg_right (condH_nonneg hp _ _)
  apply (any_code hp f).trans
  rw [deletionMaxHardScore, detScore, condMI_push_source, condH_push_source, condH_push_source]
  have hi := two_info hp (fun x => x) f
  change condMI _ _ _ _ = nCondTC (fun i => coordinateView (alpha := α) i) p f at hi
  rw [← hi, add_assoc]
  exact add_le_add le_rfl (sup'_le univ_nonempty _ (fun D _ => h D))

lemma hard_bridge (hp : IsPMF p) : deletionMaxT (m := 1) p ≤ T (push readPair p) := by
  have hpair : IsPMF (push readPair p) := isPMF_push hp
  obtain ⟨g,hg⟩ := exists_T_optimal_code hpair
  rw [← hg, Latent.ofFunction_score_eq_detScore]
  exact hard_pair hp g

lemma soft_bridge (hp : IsPMF p) : tau (push readPair p) ≤ 2 * deletionMaxTau (m := 1) p := by
  have : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  rw [deletionMaxTau, Real.mul_iInf_of_nonneg zero_le_two]
  exact le_ciInf fun V => (tau_le_score (paired V)).trans (paired_score V)

theorem upper (hp : IsPMF p) :
    deletionMaxT (m := 1) p ≤ 349/25 * deletionMaxTau (m := 1) p := by
  apply (hard_bridge hp).trans
  apply (Compress.pair (isPMF_push hp)).trans
  linarith only [soft_bridge hp]

end
end Solution.Two
