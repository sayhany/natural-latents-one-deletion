import Solution.Field.Stein.Barrier

/-!
# Interpolating tests at two endpoints

Keep the reference value and the breakpoints fixed. Only the
central penalty is nonlinear in the free fraction, and its
convexity gives the required direction of the estimate.
-/

namespace Solution.Field.Stein
open stoch_to_det Signals Finset Real
noncomputable section

variable {j : Regime} {u v w r h a : ℝ}

lemma debit_convex (j : Regime) (z : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    debit j ((1-a)*u+a*v) z r ≤ (1-a)*debit j u z r + a*debit j v z r := by
  cases j with
  | plain | low | wide => simp [debit,penalty]
  | part b =>
    let x := b.line r (7/20*u*min z 1) - b.rates.a
    let y := b.line r (7/20*v*min z 1) - b.rates.a
    have he : b.line r (7/20*((1-a)*u+a*v)*min z 1) - b.rates.a = (1-a)*x+a*y := by
      unfold x y Band.line
      ring
    simp only [debit,penalty,Band.penalty,he,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) b.pos.1.le)
    change ((1-a)*x+a*y)^2 ≤ (1-a)*x^2+a*y^2
    linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (sq_nonneg (x-y))]

lemma face_blend (j : Regime) (u v r z a : ℝ) :
    face j ((1-a)*u+a*v) z r = (1-a)*face j u z r + a*face j v z r := by
  cases j <;> simp only [face,line,Band.support] <;> ring

theorem blend {F G H P Q R : ℝ → ℝ} (hu : Barrier j u w r h F G H)
    (hv : Barrier j v w r h P Q R) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Barrier j ((1-a)*u+a*v) w r h (fun y => (1-a)*F y+a*P y)
      (fun y => (1-a)*G y+a*Q y) (fun y => (1-a)*H y+a*R y) := by
  have ha0 := sub_nonneg.mpr ha'
  refine ⟨reflects_blend hu.oddF hv.oddF,reflects_blend hu.oddG hv.oddG,
    reflects_blend hu.oddH hv.oddH,?_,?_,?_,
    ordered_blend hu.join hv.join ha ha',ordered_blend hu.join' hv.join' ha ha'⟩
  · intro y hy
    have he := add_le_add (mul_le_mul_of_nonneg_left (hu.inside y hy) ha0)
      (mul_le_mul_of_nonneg_left (hv.inside y hy) ha)
    have hs := debit_convex (u := u) (v := v) (r := r) j (y^2) ha ha'
    unfold diff gain target bracket at he ⊢
    exact le_trans (by linarith only [hs]) (he.trans_eq (by ring))
  · intro y hl hr
    have he := add_le_add (mul_le_mul_of_nonneg_left (hu.middle y hl hr) ha0)
      (mul_le_mul_of_nonneg_left (hv.middle y hl hr) ha)
    rw [face_blend]
    unfold diff target at he ⊢
    exact le_trans (by ring_nf; exact le_refl _) (he.trans_eq (by ring))
  intro y
  have he := add_le_add (mul_le_mul_of_nonneg_left (hu.outside y) ha0)
    (mul_le_mul_of_nonneg_left (hv.outside y) ha)
  unfold diff target at he ⊢
  exact le_trans (by ring_nf; exact le_refl _) (he.trans_eq (by ring))

end
end Solution.Field.Stein
