import Solution.FiniteLaw.Scores

/-!
# From counts to normalized laws
-/

namespace Solution.FiniteLaw
open stoch_to_det Finset Signals
noncomputable section

variable {d m k : ℕ} (X : Words d m) (M : ℕ) (p : Counts m) (q : Fin k → Counts m)

def unitLaw (i : Fin m) := (M:ℝ)⁻¹ * weights p i

def combine (q : Fin k → Counts m) : Counts m := fun i => (List.ofFn fun j => q j i).sum

lemma unit_mass (p : Counts m) : mass (unitLaw M p) = (M:ℝ)⁻¹ * size p := by
  simp [unitLaw,mass,← mul_sum,weights,size,List.sum_ofFn]

lemma unit_split (hm : 0 < M) (hp : size (combine q) = M)
    (hq : ∀ j, 0 < size (q j)) :
    Split (unitLaw M (combine q)) (fun j => unitLaw M (q j)) := by
  have hu (s : Counts m) : IsFinMeas (unitLaw M s) :=
    fun i => mul_nonneg (by positivity) (weights_nn s i)
  refine ⟨⟨hu _,?_⟩,fun j => hu _,?_,?_⟩
  · rw [unit_mass,hp,inv_mul_cancel₀ (by positivity)]
  · intro j; rw [unit_mass]; exact mul_pos (by positivity) (by exact_mod_cast hq j)
  · intro i; simp [unitLaw,weights,combine,List.sum_ofFn,mul_sum]

lemma H_unit {α : Type} [Fintype α] [DecidableEq α] (f : Fin m → α) :
    Hvar f (unitLaw M p) = (M:ℝ)⁻¹ * Hvar f (weights p) := by
  unfold unitLaw
  rw [Hvar,push_smul,H_smul (isFinMeas_push (weights_nn p)) (by positivity)]
  rfl

lemma dep_unit : dep X (unitLaw M p) = (M:ℝ)⁻¹ * dep X (weights p) := by
  simp only [dep,H_unit,mul_sum,mul_sub]

lemma loss_unit (i : Fin d) : loss X (unitLaw M p) i = (M:ℝ)⁻¹ * loss X (weights p) i := by
  simp only [loss,H_unit,mul_sub]

lemma soft_unit (i : Fin d) :
    soft X (unitLaw M p) (fun j => unitLaw M (q j)) i =
      (M:ℝ)⁻¹ * soft X (weights p) (fun j => weights (q j)) i := by
  simp only [soft,dep_unit,loss_unit,mul_sub,mul_add,mul_sum]

lemma charge_unit (f : Fin m → Bool) (i : Fin d) :
    charge X (unitLaw M p) f i = (M:ℝ)⁻¹ * charge X (weights p) f i := by
  have he : part (unitLaw M p) f = unitLaw M (select p f) := by
    funext s
    simp [unitLaw,part,weights,select,mul_ite]
  have he' : part (weights p) f = weights (select p f) := by
    funext s
    simp [part,weights,select]
  simp only [charge,condH,he,he',dep_unit,H_unit,mul_sub,mul_add]

end
end Solution.FiniteLaw
