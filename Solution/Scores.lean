import Solution.Signal
import stoch_to_det.NVarAllDeletion

/-!
# One-deletion scores for binary variables

Express the conditional total correlation and the information about a
missing coordinate as averages over the components of a finite latent.
-/

namespace Solution.Signals
open stoch_to_det Finset
noncomputable section

variable {n : ℕ} {p : Cube n → ℝ}

def dropOne (i : Fin n) : DeletionSet n 1 := ⟨{i}, card_singleton i⟩

abbrev rest (D : DeletionSet n 1) : Cube n → Cube n := survivorBlockView D

def missing (p : Cube n → ℝ) (D : DeletionSet n 1) := H p - Hvar (rest D) p

lemma H_inj {α : Type} [Fintype α] [DecidableEq α]
    (hp : IsPMF p) {f : Cube n → α} (hf : Function.Injective f) : Hvar f p = H p := by
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  have h := Hvar_eq_of_leftInverse hp (Equiv.refl _) f g hg
  exact h.trans (H_push_equiv (Equiv.refl _) p hp)

lemma rest_inj (i : Fin n) :
    Function.Injective (fun x : Cube n => (coordinateView i x, rest (dropOne i) x)) := by
  intro x y h
  funext j
  by_cases hj : j = i
  · subst j
    exact congrArg Prod.fst h
  · simpa [rest, survivorBlockView, maskOn, dropOne, hj] using
      congrFun (congrArg Prod.snd h) j

lemma exists_drop (D : DeletionSet n 1) : ∃ i, D = dropOne i := by
  obtain ⟨i, hi⟩ := card_eq_one.mp D.2
  exact ⟨i, Subtype.ext hi⟩

lemma deletion_info (V : NLatent p) (D : DeletionSet n 1) :
    condMI (fun w : V.ι × Cube n => w.1) (fun w => deletedBlockView D w.2)
        (fun w => rest D w.2) V.joint =
      missing p D - ∑ v, V.prior v * missing (V.comp v) D := by
  let f : Fin 1 → Cube n → Cube n := fun _ => deletedBlockView D
  let g : Fin 1 → Cube n → Cube n := fun _ => rest D
  have h := V.condMI_view (f := f) (g := g) 0
  have hcond {r : Cube n → ℝ} (hr : IsPMF r) : condH (f 0) (g 0) r = missing r D := by
    unfold condH
    rw [H_inj hr (deleted_survivor_injective D)]
    rfl
  have hp : IsPMF p := V.push_snd_joint ▸ isPMF_push (f := Prod.snd) V.joint_isPMF
  rw [hcond hp] at h
  simp_rw [fun v => hcond (V.comp_isPMF v)] at h
  exact h

lemma tc_prior (V : NLatent p) :
    (∑ i, condH (fun w : V.ι × Cube n => w.2 i) (fun w => w.1) V.joint) -
        condH (fun w : V.ι × Cube n => w.2) (fun w => w.1) V.joint =
      ∑ v, V.prior v * tc (V.comp v) := by
  have h (i : Fin n) := V.condH_view_prior (coordinateView i)
  have h' := V.condH_view_prior (fun x : Cube n => x)
  have hid (v : V.ι) : Hvar (fun x : Cube n => x) (V.comp v) = H (V.comp v) :=
    H_inj (V.comp_isPMF v) (fun _ _ hxy => hxy)
  simp_rw [hid] at h'
  change (∑ i, condH (fun w : V.ι × Cube n => coordinateView i w.2)
    (fun w => w.1) V.joint) - _ = _
  simp_rw [h]
  rw [h', sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  unfold tc
  rw [mul_sub, mul_sum]
  rfl

end
end Solution.Signals
