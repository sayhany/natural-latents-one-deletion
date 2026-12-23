import Solution.Coarse.Contraction

/-!
# From divergence to conditional entropy

Restrict the contact law to each value of a test C. The sum of
the weighted divergences of these restrictions after observing
a statistic equals the information between C and that statistic.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset Real Solution.Divergence
noncomputable section

variable {Ω B X A Γ : Type} [Fintype Ω] [Fintype B] [DecidableEq B]
    [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
    [Fintype Γ] [DecidableEq Γ]

section Fibers
variable {p q : Ω → ℝ}

def priceOf (p q : Ω → ℝ) (f : Ω → B) :=
  -log 2 * Hvar f q - ∑ x, q x * log (push f p (f x))

lemma scaled_price (p : Ω → ℝ) (hq : IsPMF q) {t : ℝ} (ht : 0 ≤ t) (f : Ω → B) :
    priceOf p (fun x => t*q x) f = t * divg (push f q) (push f p) := by
  rw [priceOf,Hvar,push_smul,H_smul (isPMF_push hq).nonneg ht,divg_entropy (isPMF_push hq),
    sum_push_mul]
  simp only [mul_assoc,← mul_sum]
  ring

lemma price_average (hp : IsPMF p) (f : Ω → B) (C : Ω → Γ) :
    ∑ c, priceOf p (fun x => if C x = c then p x else 0) f =
      log 2 * (Hvar C p - condH C f p) := by
  have he := MI_comm hp f C
  have hs : Hvar C p - condH C f p = Hvar f p - condH f C p := by
    unfold MI at he
    unfold condH
    linarith only [he]
  rw [hs,condH_eq_sum_H_fibers hp]
  simp only [priceOf,Hvar,sum_sub_distrib,← mul_sum]
  rw [sum_comm (f := fun c x => (if C x = c then p x else 0)*log (push f p (f x)))]
  simp only [← sum_mul,sum_ite_eq,mem_univ,if_true]
  have ht := entropy_log (isPMF_push (f := f) hp)
  rw [sum_push_mul] at ht
  linarith only [ht]

lemma split_measure (hp : IsPMF p) (hq : IsFinMeas q) (ha : AbsCont q p) :
    ∃ t r, 0 ≤ t ∧ IsPMF r ∧ AbsCont r p ∧ q = fun x => t * r x := by
  have hn : 0 ≤ mass q := sum_nonneg fun x _ => hq x
  rcases hn.eq_or_lt with hz|hz
  · refine ⟨0,p,le_rfl,hp,fun _ h => h,?_⟩
    funext x
    have hl : q x ≤ mass q := single_le_sum (fun y _ => hq y) (mem_univ _)
    linarith only [hz,hl,hq x]
  refine ⟨mass q,fun x => q x / mass q,hn,⟨fun x => div_nonneg (hq x) hn,?_⟩,?_,?_⟩
  · unfold mass
    rw [← sum_div]
    exact div_self hz.ne'
  · intro x hx
    simp only [ha x hx,zero_div]
  funext x
  exact (mul_div_cancel₀ _ hz.ne').symm

end Fibers

lemma contact_information {p : X × A → ℝ} {S : Finset (X × A)} {w : X × A → ℝ}
    (hw : Feasible S w) (hp : IsContact S w p) (f : X → B) (C : X × A → Γ) :
    Hvar C p ≤ 2*condH C (f ∘ Prod.fst) p + 2*condH C Prod.snd p -
      3*condH C (jointView f) p := by
  let q := fun c (x : X × A) => if C x = c then p x else 0
  have hi (c : Γ) : 2*priceOf p (q c) (f ∘ Prod.fst) + 2*priceOf p (q c) Prod.snd ≤
      3*priceOf p (q c) (jointView f) := by
    have hn : IsFinMeas (q c) := fun x =>
      ite_nonneg (hp.1.nonneg x) le_rfl
    have ha : AbsCont (q c) p := fun x hx => by simp [q,hx]
    obtain ⟨t,r,ht,hr,ha',he⟩ := split_measure hp.1 hn ha
    rw [he,scaled_price p hr ht,scaled_price p hr ht,scaled_price p hr ht]
    have hh := projected_contraction hw hp hr ha' f
    unfold mY at hh
    linarith only [mul_le_mul_of_nonneg_left hh ht]
  have he := sum_le_sum (s := univ) fun c _ => hi c
  simp only [sum_add_distrib,← mul_sum,q,price_average hp.1] at he
  apply le_of_mul_le_mul_left _ (log_pos one_lt_two)
  linarith only [he]

end
end Solution.Replicas
