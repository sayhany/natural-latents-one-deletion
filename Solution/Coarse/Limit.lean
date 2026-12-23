import Solution.Replica
import Solution.Compress

/-!
# Extending the seeded estimate to all posterior pairs

Mix each component with a small amount of the source law. The
posterior pair then has rectangular support. The score of this
latent converges to the original score as the amount tends to zero.
-/

namespace Solution.Compress
open stoch_to_det FiniteInfo Finset
noncomputable section

open Solution.Replicas

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ}

variable (V : NLatent p)

def level (s : ℝ) := min 1 |s|

def smooth (s : ℝ) : NLatent p where
  ι := V.ι
  fin := V.fin
  dec := V.dec
  prior := V.prior
  comp i x := (1-level s)*V.comp i x + level s*p x
  prior_isPMF := V.prior_isPMF
  comp_isPMF i := by
    have h : 0 ≤ level s := le_min zero_le_one (abs_nonneg _)
    have hu : 0 ≤ 1-level s := sub_nonneg.mpr (min_le_left _ _)
    refine ⟨fun x => add_nonneg (mul_nonneg hu ((V.comp_isPMF i).nonneg x))
      (mul_nonneg h (V.base_isPMF.nonneg x)),?_⟩
    have hp : ∑ x, p x = 1 := V.base_isPMF.total
    have hc : ∑ x, V.comp i x = 1 := (V.comp_isPMF i).total
    simp [mass,sum_add_distrib,← mul_sum,hp,hc]
  mixture x := by
    have ht : ∑ i, V.prior i = 1 := V.prior_isPMF.total
    simp only [mul_add,mul_left_comm (V.prior _) (1-level s),sum_add_distrib,← mul_sum,
      ← sum_mul,V.mixture,ht]
    ring

lemma smooth_zero : smooth V 0 = V := by
  cases V
  simp [smooth,level]

lemma full_support {s : ℝ} (hs : 0 < s) :
    IsConnected (support (smooth V s).posteriorPairLaw) := by
  have he (x : Ω) (i : (smooth V s).ι) : (smooth V s).posteriorPairLaw (x,i) =
      V.prior i * ((1-level s)*V.comp i x + level s*p x) := by
    rw [NLatent.posteriorPairLaw,push,sum_filter,sum_eq_single (i,x)]
    · simp [NLatent.joint,smooth]
    · rintro ⟨j,y⟩ _ h
      exact if_neg (fun hh => h (Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh)))
    · simp
  rintro ⟨x,i⟩ hxi ⟨y,j⟩ hyj
  have hc : (x,j) ∈ support (smooth V s).posteriorPairLaw := by
    simp only [support,mem_filter,mem_univ,true_and,he] at hxi hyj ⊢
    have hx : 0 < p x := lt_of_le_of_ne (V.base_isPMF.nonneg x) (by
      intro h
      have hi := joint_eq (smooth V s) i x
      rw [← h,zero_mul] at hi
      exact hxi hi)
    have hj := left_ne_zero_of_mul hyj
    have h₀ : 0 < level s := lt_min zero_lt_one (abs_pos.mpr hs.ne')
    exact mul_ne_zero hj (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) ((V.comp_isPMF j).nonneg x))
      (mul_pos h₀ hx)).ne'
  exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single ⟨hxi,hc,Or.inl rfl⟩)
    ⟨hc,hyj,Or.inr rfl⟩

omit [DecidableEq Ω] in
lemma cont_entropy {m : ℝ → Ω → ℝ} (hp : ∀ s, IsPMF (m s)) (hc : Continuous m)
    {β : Type} [Fintype β] [DecidableEq β] (f : Ω → β) :
    Continuous (fun s => Hvar f (m s)) := by
  have he (s : ℝ) : Hvar f (m s) = nContinuousEntropy (push f (m s)) :=
    H_eq_nContinuousEntropy (isPMF_push (hp s))
  simp only [he]
  exact continuous_nContinuousEntropy.comp ((continuous_push_map_n f).comp hc)

omit [DecidableEq Ω] in
lemma cont_info {m : ℝ → Ω → ℝ} (hp : ∀ s, IsPMF (m s)) (hc : Continuous m)
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    Continuous (fun s => condMI f g h (m s)) := by
  unfold condMI
  exact (((cont_entropy hp hc _).add (cont_entropy hp hc _)).sub
    (cont_entropy hp hc _)).sub (cont_entropy hp hc _)

def flow (s : ℝ) : V.ι × Ω → ℝ := (smooth V s).joint

lemma joint_cont : Continuous (flow V) := by
  apply continuous_pi
  intro w
  change Continuous (fun s => V.prior w.1*((1-level s)*V.comp w.1 w.2+level s*p w.2))
  unfold level
  fun_prop


section Extension

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  {m : Source n α → ℝ} [Nonempty (DeletionSet n 1)] (U : NLatent m)

omit [Inhabited α] [Nonempty (DeletionSet n 1)] in
lemma cont_tc : Continuous (fun s => conditionalTC (smooth U s)) := by
  have hp (s : ℝ) : IsPMF (flow U s) := (smooth U s).joint_isPMF
  have hi {γ : Type} [Fintype γ] [DecidableEq γ] (f : U.ι × Source n α → γ) :
      Continuous (fun s => condH f Prod.fst (flow U s)) :=
    (cont_entropy hp (joint_cont U) (fun w => (f w,w.1))).sub (cont_entropy hp (joint_cont U) Prod.fst)
  have hc (i : Fin n) := hi (fun w => w.2 i)
  exact (continuous_finsetSum univ (fun i _ => hc i)).sub (hi Prod.snd)

lemma cont_worst : Continuous (fun s => worst (smooth U s)) := by
  have hp (s : ℝ) : IsPMF (flow U s) := (smooth U s).joint_isPMF
  let F := fun (D : DeletionSet n 1) (s : ℝ) => cost (smooth U s) D
  have hr (D : DeletionSet n 1) : Continuous (F D) :=
    cont_info hp (joint_cont U) Prod.fst (fun w => deletedBlockView D w.2)
      (fun w => survivorBlockView D w.2)
  have ht := Continuous.finset_sup' (f := F) univ_nonempty (fun i _ => hr i)
  convert ht using 1
  funext s
  simp only [worst,Finset.sup'_apply,F]

lemma extend_bound (K : ℝ) (h : ∀ V : NLatent m, IsConnected (support V.posteriorPairLaw) →
    deletionMaxT (m := 1) m ≤ K * V.deletionMaxScore (m := 1)) :
    deletionMaxT (m := 1) m ≤ K * U.deletionMaxScore (m := 1) := by
  let S := {s : ℝ | deletionMaxT (m := 1) m ≤ K * (smooth U s).deletionMaxScore (m := 1)}
  have hc : IsClosed S :=
    isClosed_le continuous_const (continuous_const.mul ((cont_tc U).add (cont_worst U)))
  have hs : Set.Ioi (0:ℝ) ⊆ S := fun s ht => h _ (full_support U ht)
  have hh : (0:ℝ) ∈ closure (Set.Ioi 0) := by simp [closure_Ioi]
  simpa only [S,Set.mem_ofPred_eq,smooth_zero] using hc.closure_subset (closure_mono hs hh)

end Extension

end
end Solution.Compress
