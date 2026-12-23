import Solution.Coarse.Information
import Solution.Olson.Ledger

/-!
# Joint law of an independent seed and two posterior samples

Concavity of entropy and conditional entropy give upper bounds
for averages over the seed.
-/

namespace Solution.Compress
open stoch_to_det FiniteInfo Finset
noncomputable section

open Olson

variable {Ω β δ ι : Type} [Fintype Ω]
  [Fintype β] [DecidableEq β]
  [Fintype δ] [DecidableEq δ] [Fintype ι] [DecidableEq ι] {p : Ω → ℝ} {r : ι → ℝ}

def independent (r : ι → ℝ) (p : Ω → ℝ) (u : ι × Ω) := r u.1*p u.2

lemma average_cond (hr : IsPMF r) (hp : IsPMF p) (z : ι → Ω → δ) (B : ι → Ω → β) :
    (∑ e, r e * condH (z e) (B e) p) ≤
      condH (fun u : ι × Ω => z u.1 u.2) (fun u => B u.1 u.2) (independent r p) := by
  let C := fun u : ι × Ω => B u.1 u.2
  have ht := Hvar_seed_product hr hp (fun e w => (z e w,B e w))
  have hb := Hvar_seed_product hr hp B
  have he := Hvar_equiv (product_isPMF_dom hr hp)
    (fun u : ι × Ω => ((z u.1 u.2,B u.1 u.2),u.1)) (Equiv.prodAssoc δ β ι)
  simp only [Equiv.prodAssoc_apply] at he
  apply le_trans _ (less_info (product_isPMF_dom hr hp) (fun u => z u.1 u.2)
    (fun w => (C w,w.1)) Prod.fst)
  unfold condH C
  rw [he,ht,hb]
  simp only [mul_sub,sum_sub_distrib]
  exact le_of_eq (by ring)

lemma average_entropy (hr : IsPMF r) (hp : IsPMF p) (z : ι → Ω → δ) :
    (∑ e, r e * Hvar (z e) p) ≤
      Hvar (fun u : ι × Ω => z u.1 u.2) (independent r p) := by
  let Z := fun u : ι × Ω => z u.1 u.2
  have ht := ledger_condH_seed hr hp Z
  have hi := MI_nonneg (product_isPMF_dom hr hp) Z Prod.fst
  change _ ≤ Hvar Z (fun w : ι × Ω => r w.1*p w.2)
  unfold condH at ht
  unfold MI at hi
  dsimp only [Z] at *
  linarith only [ht,hi]

end
end Solution.Compress
