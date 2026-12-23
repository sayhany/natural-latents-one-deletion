import Solution.Divergence
import stoch_to_det.Duality
import stoch_to_det.NVarAllDeletion

/-!
# Entropy contraction after coarsening a contact

A contact is hypercontractive with exponents 3/2, 3/2. Its
inequality passes to every statistic of the first coordinate.
Apply it to powers of two marginal likelihood ratios to get the
relative entropy inequality on the smaller pair.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset Real Solution.Divergence
noncomputable section

variable {Ω B X A : Type} [Fintype Ω] [Fintype B] [DecidableEq B]
    [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]

section Tilt
variable {p q : Ω → ℝ}

def ratioPow (q p : Ω → ℝ) (x : Ω) :=
  (q x / p x)^((2:ℝ)/3)

lemma ratioPow_nn (hq : IsPMF q) (hp : IsPMF p) (x : Ω) : 0 ≤ ratioPow q p x :=
  Real.rpow_nonneg (div_nonneg (hq.nonneg x) (hp.nonneg x)) _

lemma ratioPow_norm (hq : IsPMF q) (hp : IsPMF p) (ha : AbsCont q p) :
    ∑ x, p x * (ratioPow q p x)^((3:ℝ)/2) = 1 := by
  apply Eq.trans _ (one hq)
  refine sum_congr rfl fun x _ => ?_
  unfold ratioPow
  rw [← Real.rpow_mul (div_nonneg (hq.nonneg x) (hp.nonneg x)),
    show (2:ℝ)/3*(3/2) = 1 by norm_num,Real.rpow_one]
  by_cases he : p x = 0
  · simp [he,ha x he]
  field_simp

omit [Fintype B] in
lemma push_pos_of_pos (hq : IsPMF q) (f : Ω → B) {x : Ω} (hx : q x ≠ 0) :
    0 < push f q (f x) := by
  apply (lt_of_le_of_ne (hq.nonneg x) (Ne.symm hx)).trans_le
  exact single_le_sum (fun t _ => hq.nonneg t) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

omit [Fintype B] in
lemma push_abs (hp : IsPMF p) (ha : AbsCont q p) (f : Ω → B) :
    AbsCont (push f q) (push f p) := by
  intro b hb
  apply sum_eq_zero
  intro x hx
  apply ha
  by_contra hn
  have he := push_pos_of_pos hp f hn
  rw [(mem_filter.mp hx).2,hb] at he
  exact lt_irrefl _ he

lemma ratioPow_log (hq : IsPMF q) (hp : IsPMF p) (ha : AbsCont q p) {x : Ω} (hx : q x ≠ 0) :
    0 < ratioPow q p x ∧ log (ratioPow q p x) = 2/3*(log (q x)-log (p x)) := by
  have hp' : p x ≠ 0 := mt (ha x) hx
  have h := div_pos (lt_of_le_of_ne (hq.nonneg x) hx.symm)
    (lt_of_le_of_ne (hp.nonneg x) hp'.symm)
  exact ⟨Real.rpow_pos_of_pos h _,by rw [ratioPow,Real.log_rpow h,Real.log_div hx hp']⟩

lemma ratioPow_view (hq : IsPMF q) (hp : IsPMF p) (ha : AbsCont q p) (f : Ω → B) :
    ∑ x, p x * ratioPow (push f q) (push f p) (f x) ^ ((3:ℝ)/2) = 1 := by
  rw [← sum_push_mul f p (fun y => ratioPow (push f q) (push f p) y ^ ((3:ℝ)/2))]
  exact ratioPow_norm (isPMF_push hq) (isPMF_push hp) (push_abs hp ha f)

end Tilt

section Contact

variable {p q : X × A → ℝ} {S : Finset (X × A)} {w : X × A → ℝ}

def jointView (f : X → B) (z : X × A) := (f z.1,z.2)

lemma contact_product (hw : Feasible S w) (hp : IsContact S w p)
    (hq : IsPMF q) (ha : AbsCont q p) (f : X → B) :
    ∑ z, push (jointView f) p z *
      (ratioPow (push (f ∘ Prod.fst) q) (push (f ∘ Prod.fst) p) z.1 *
        ratioPow (mY q) (mY p) z.2) ≤ 1 := by
  let g := fun x => ratioPow (push (f ∘ Prod.fst) q) (push (f ∘ Prod.fst) p) (f x)
  let k := ratioPow (mY q) (mY p)
  have hg (x : X) : 0 ≤ g x := ratioPow_nn (isPMF_push hq) (isPMF_push hp.1) _
  have hk (a : A) : 0 ≤ k a := ratioPow_nn (isPMF_push hq) (isPMF_push hp.1) _
  have hx : ∑ x, mX p x * g x ^ ((3:ℝ)/2) = 1 := by
    rw [mX,sum_push_mul Prod.fst p (fun x => g x ^ ((3:ℝ)/2))]
    exact ratioPow_view hq hp.1 ha (f ∘ Prod.fst)
  have hy : ∑ y, mY p y * k y ^ ((3:ℝ)/2) = 1 :=
    ratioPow_norm (isPMF_push hq) (isPMF_push hp.1) (push_abs hp.1 ha Prod.snd)
  have he := contact_hypercontractive hw hp hg hk
  rw [hx,hy,Real.one_rpow,one_mul] at he
  rw [sum_push_mul]
  change ∑ z, p z * (g z.1 * k z.2) ≤ 1
  simp only [← mul_assoc]
  apply le_trans _ he
  exact le_of_eq (sum_subset (subset_univ S) (fun z _ hz => by rw [hp.2.1 z hz,zero_mul,zero_mul])).symm

end Contact

lemma pair_payment {p q : B × A → ℝ} (hp : IsPMF p) (hq : IsPMF q) (ha : AbsCont q p)
    (h : ∑ z, p z * (ratioPow (mX q) (mX p) z.1 * ratioPow (mY q) (mY p) z.2) ≤ 1) :
    2*divg (mX q) (mX p) + 2*divg (mY q) (mY p) ≤ 3*divg q p := by
  let F := ratioPow (mX q) (mX p)
  let G := ratioPow (mY q) (mY p)
  let L := fun b => log (mX q b) - log (mX p b)
  let R := fun a => log (mY q a) - log (mY p a)
  have he (z : B × A) :
      q z * L z.1 + q z * R z.2 ≤
      3/2*(q z * (log (q z)-log (p z)) + p z*(F z.1*G z.2) - q z) := by
    by_cases hz : q z = 0
    · have hl : 0 ≤ F z.1 := ratioPow_nn (isPMF_push hq) (isPMF_push hp) _
      have hr : 0 ≤ G z.2 := ratioPow_nn (isPMF_push hq) (isPMF_push hp) _
      linarith only [hz,mul_nonneg (hp.nonneg z) (mul_nonneg hl hr),congrArg (· * L z.1) hz,
        congrArg (· * R z.2) hz,congrArg (· * (log (q z)-log (p z))) hz]
    have hx : 0 < F z.1 ∧ log (F z.1) = 2/3*L z.1 :=
      ratioPow_log (isPMF_push hq) (isPMF_push hp) (push_abs hp ha Prod.fst)
        (push_pos_of_pos hq _ hz).ne'
    have hy : 0 < G z.2 ∧ log (G z.2) = 2/3*R z.2 :=
      ratioPow_log (isPMF_push hq) (isPMF_push hp) (push_abs hp ha Prod.snd)
        (push_pos_of_pos hq _ hz).ne'
    have hp' : 0 < p z := lt_of_le_of_ne (hp.nonneg z) (Ne.symm (mt (ha z) hz))
    have ht := δ_nonneg (hq.nonneg z) (mul_pos hp' (mul_pos hx.1 hy.1)).le
      (fun hn => ((mul_pos hp' (mul_pos hx.1 hy.1)).ne' hn).elim)
    rw [δ,log_mul hp'.ne' (mul_pos hx.1 hy.1).ne',log_mul hx.1.ne' hy.1.ne',hx.2,hy.2] at ht
    linarith only [ht]
  have ht := sum_le_sum (s := univ) fun z _ => he z
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,one hq] at ht
  rw [← sum_push_mul Prod.fst q L,← sum_push_mul Prod.snd q R] at ht
  change (∑ z, p z * (F z.1*G z.2)) ≤ 1 at h
  change divg (mX q) (mX p) + divg (mY q) (mY p) ≤
    3/2*(divg q p + (∑ z, p z*(F z.1*G z.2))-1) at ht
  linarith only [h,ht]

lemma projected_contraction {p q : X × A → ℝ} {S : Finset (X × A)} {w : X × A → ℝ}
    (hw : Feasible S w) (hp : IsContact S w p) (hq : IsPMF q) (ha : AbsCont q p) (f : X → B) :
    2*divg (push (f ∘ Prod.fst) q) (push (f ∘ Prod.fst) p) + 2*divg (mY q) (mY p) ≤
      3*divg (push (jointView f) q) (push (jointView f) p) := by
  have he := pair_payment (isPMF_push hp.1) (isPMF_push hq) (push_abs hp.1 ha (jointView f))
  simp only [mX,mY,push_push] at he
  exact he (contact_product hw hp hq ha f)

end
end Solution.Replicas
