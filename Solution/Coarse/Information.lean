import stoch_to_det.NVarAllDeletion

/-!
# Separate control of two errors

For a label Z formed from X and A, compare the entropy given B
to the two conditional entropies of Z under the pair law. The
other inequality controls the unconditional label entropy.
-/

namespace Solution.Compress
open stoch_to_det FiniteInfo Finset
noncomputable section

variable {Ω α β γ δ ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype δ] [DecidableEq δ] [Fintype ι] [DecidableEq ι] {p : Ω → ℝ}

lemma less_info (hp : IsPMF p) (B : Ω → β) (X : Ω → α) (f : α → γ) :
    condH B X p ≤ condH B (fun w => f (X w)) p := by
  have h := condH_pair_condition_le hp B X (fun w => f (X w))
  have ht := Hvar_eq_of_leftInverse hp X (fun x => (x,f x)) Prod.fst (fun _ => rfl)
  have hb := Hvar_eq_of_leftInverse hp (fun w => (B w,X w))
    (fun t => (t.1,t.2,f t.2)) (fun z => (z.1,z.2.1)) (fun _ => rfl)
  unfold condH at h ⊢
  simp only [Function.comp_def] at hb ht
  rw [hb,ht] at h
  exact h

lemma extend_right (hp : IsPMF p) (B : Ω → β) (X : Ω → α) (A : Ω → γ) (Z : Ω → δ) :
    condMI B X Z p ≤ condMI B A Z p + condMI B X (fun w => (A w, Z w)) p := by
  rw [condMI_eq_condH_sub_pair hp,condMI_eq_condH_sub_pair hp,condMI_eq_condH_sub_pair hp]
  linarith only [less_info hp B (fun w => (X w,A w,Z w)) (fun t => (t.1,t.2.2))]

lemma paid_label (hp : IsPMF p) (B : Ω → β) (X : Ω → α) (A : Ω → γ) (Z : Ω → δ) :
    condH Z B p ≤ condH Z X p + condH Z A p + condMI X A B p := by
  have h := extend_right hp X Z A B
  rw [condMI_comm hp X Z,condMI_comm hp X Z,
    condMI_eq_condH_sub_pair hp Z X B] at h
  linarith only [h,condMI_le_condH_left hp Z X (fun w => (A w,B w)),
    less_info hp Z (fun w => (X w,B w)) Prod.fst,
    less_info hp Z (fun w => (A w,B w)) Prod.fst]

lemma pair_entropy (hp : IsPMF p) (X : Ω → α) (A : Ω → γ) (Z : Ω → δ) :
    Hvar Z p ≤ Hvar X p - condH X A p + condH Z X p + condH Z A p := by
  have h₁ : condH X A p ≤ condMI X Z A p + condH X Z p := by
    rw [condMI_eq_condH_sub_pair hp]
    linarith only [less_info hp X (fun w => (Z w,A w)) Prod.fst]
  have h₂ : condMI X Z A p ≤ condH Z A p :=
    (condMI_comm hp X Z A).le.trans (condMI_le_condH_left hp Z X A)
  have hh : Hvar (fun w => (Z w,X w)) p = Hvar (fun w => (X w,Z w)) p :=
    Hvar_equiv hp (fun w => (X w,Z w)) (Equiv.prodComm _ _)
  unfold condH at *
  linarith only [h₁,h₂,hh]

end
end Solution.Compress
