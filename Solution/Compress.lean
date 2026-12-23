import Solution.Coarse.Product

/-!
# Posterior compression by independent tables

Use the posterior replica reduction from the pinned library's
NVarPosteriorCompression for each fixed pair code. Sample a whole
table of posterior labels by the product formula. Evaluating at the
observation reproduces the replica law. For the label entropy given a second
posterior draw we pay both pair recovery costs and one replica defect.
-/

namespace Solution.Compress
open stoch_to_det FiniteInfo Finset
noncomputable section

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ}

def row (V : NLatent p) (x : Ω) (i : V.ι) := if p x = 0 then V.prior i else V.post i x

lemma row_pmf (V : NLatent p) (x : Ω) : IsPMF (row V x) := by
  change IsPMF (fun i => row V x i)
  by_cases hx : p x = 0
  · simpa only [row,hx,↓reduceIte] using V.prior_isPMF
  simpa only [row,hx,↓reduceIte] using
    (show IsPMF (fun i => V.post i x) from ⟨fun i => V.post_nonneg i x,
      V.sum_post_of_pos x (lt_of_le_of_ne (V.base_isPMF.nonneg x) (Ne.symm hx))⟩)

abbrev Table (V : NLatent p) := Ω → V.ι

def seeds (V : NLatent p) (e : Table V) : ℝ := ∏ y, row V y (e y)

lemma row_total (V : NLatent p) (x : Ω) : ∑ i, row V x i = 1 := (row_pmf V x).total

lemma seeds_pmf (V : NLatent p) : IsPMF (seeds V) := by
  refine ⟨fun e => prod_nonneg fun x _ => (row_pmf V x).nonneg _, ?_⟩
  simp only [mass,seeds,← Fintype.prod_sum,row_total,prod_const_one]

lemma evaluate (V : NLatent p) (x : Ω) (i : V.ι) :
    (∑ e : Table V, if e x = i then seeds V e else 0) = row V x i := by
  let f (y : Ω) (j : V.ι) : ℝ := if y = x then if j = i then 1 else 0 else 1
  have he (e : Table V) : (∏ y, f y (e y)) = if e x = i then 1 else 0 := by
    simp [f,prod_ite_eq']
  have hi (y : Ω) : (∑ j, row V y j * f y j) = if y = x then row V y i else 1 := by
    by_cases h : y = x
    · simp [f,h]
    · simp [f,h,row_total]
  have hm := Fintype.prod_sum (fun y j => row V y j * f y j)
  simpa only [hi,prod_ite_eq',mem_univ,↓reduceIte,prod_mul_distrib,he,mul_ite,mul_one,
    mul_zero,seeds] using hm.symm

def sample (V : NLatent p) (u : Table V × V.ι × Ω) := ((u.1 u.2.2,u.2.1),u.2.2)

def law (V : NLatent p) (u : Table V × V.ι × Ω) := seeds V u.1 * V.joint u.2

omit [DecidableEq Ω] in
lemma joint_eq (V : NLatent p) (i : V.ι) (x : Ω) : V.joint (i,x) = p x * V.post i x := by
  by_cases h : p x = 0
  · have he := V.mixture x
    rw [h] at he
    rw [h,zero_mul]
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (V.prior_isPMF.nonneg j)
      ((V.comp_isPMF j).nonneg x))).mp he i (mem_univ _)
  unfold NLatent.joint NLatent.post
  field_simp

lemma sampled (V : NLatent p) : push (sample V) (law V) = V.replicaLaw := by
  funext ⟨⟨i,j⟩,x⟩
  rw [push,sum_filter,Fintype.sum_prod_type]
  have hs (e : Table V) : (∑ w : V.ι × Ω, if sample V (e,w) = ((i,j),x)
      then law V (e,w) else 0) = (if e x = i then seeds V e else 0) * V.joint (j,x) := by
    rw [sum_eq_single (j,x)]
    · simp [sample,law,ite_mul]
    · intro w _ hw
      exact if_neg (fun h => hw (congrArg (fun u => (u.1.2,u.2)) h))
    · simp
  simp only [hs,← sum_mul,evaluate,joint_eq,NLatent.replicaLaw]
  by_cases hx : p x = 0
  · simp [hx]
  rw [row,if_neg hx]
  ring

abbrev Space (V : NLatent p) := (V.ι × V.ι) × Ω

def project (V : NLatent p) (w : Space V) := (w.2,w.1.1)

def labelEntropy (V : NLatent p) {β : Type} [Fintype β] [DecidableEq β] (f : Ω × V.ι → β) :=
  condH (f ∘ project V) (fun w : Space V => w.1.2) V.replicaLaw

lemma label_le (V : NLatent p) {β : Type} [Fintype β] [DecidableEq β] (f : Ω × V.ι → β) :
    labelEntropy V f ≤ condH f Prod.fst V.posteriorPairLaw +
      condH f Prod.snd V.posteriorPairLaw + V.replicaDefect := by
  let B := fun w : Space V => w.1.2
  let A := fun w : Space V => w.1.1
  have hs : condMI Prod.snd A B V.replicaLaw = V.replicaDefect := by
    rw [condMI_comm V.replicaLaw_isPMF]
    have he := condMI_comp_equiv_eq_of_invariant V.replicaLaw
      V.replicaSwap V.replicaLaw_swap_equiv B Prod.snd A
    simpa [A,B,NLatent.replicaSwap,NLatent.replicaDefect,Function.comp_def] using he
  have ht := paid_label V.replicaLaw_isPMF B Prod.snd A (f ∘ project V)
  rw [hs] at ht
  rw [V.posteriorPairLaw_eq_replica_push,condH_push_source,condH_push_source]
  exact ht

end
end Solution.Compress
