import Solution.Field.Stein.Check

/-!
# Certificates for the middle interval

A sector chooses one of the five available lower bounds. The same
polynomial must work in each sector. Its value after applying the
difference operator is computed by the same rule as for the center.
-/

namespace Solution.Field.Stein.Cert
noncomputable section

open CheckPoly

def piece (p q : Row) (v : Grid) (f : Row) := add (residual p q v) [f]

def middleOK (j : Regime) (p q : Row) (v : Grid) (f : Side → Row) :=
  fits j 17 (cuts j).one [] (piece p q v (f .flat)) &&
  fits j (cuts j).one (cuts j).two [] (piece p q v (f .first)) &&
  fits j (cuts j).two (cuts j).three [] (piece p q v (f .second)) &&
  fits j (cuts j).three (cuts j).four [] (piece p q v (f .third)) &&
  fits j (cuts j).four (cuts j).edge [] (piece p q v (f .fourth))

def joinOK (j : Regime) (p q x y : Row) (cs : List ℤ) :=
  fits j 0 (height j+22) cs (add [x,y] (scale (-1) [p,q]))

variable {j : Regime} {u w r h : ℝ} {p q x y g a b : Row} {v o : Grid} {cs : List ℤ} {f : Side → Row}

lemma middle_cert
    (hv : ∀ r z d, eval r z d v = denom * target j u r d)
    (hf : ∀ i r z, row r z (f i) = denom * line j i r (7/20*u*z))
    (hc : middleOK j p q v f)
    (hr : Window j r) (hh : 0 < h) (hd : (divisor j:ℝ)*h^2 ≤ 1)
    (s : ℝ) (hl : 17 ≤ 10*s^2) (hu : 10*s^2 < (cuts j).edge) :
    target j u r (h^2) ≤ face j u (s^2) r + diff h (poly p q r h) s := by
  have he : 0 ≤ eval r (s^2) (h^2) (piece p q v (f (sector j (s^2)))) := by
    have hn := sq_nonneg h
    simp only [middleOK,Bool.and_eq_true] at hc
    unfold sector
    split
    next h₁ => exact check_nn hc.1.1.1.1 hr (by push_cast; exact hl) h₁ hn hd
    next h₁ =>
      split
      next h₂ => exact check_nn hc.1.1.1.2 hr (not_lt.mp h₁) h₂ hn hd
      next h₂ =>
        split
        next h₃ => exact check_nn hc.1.1.2 hr (not_lt.mp h₂) h₃ hn hd
        next h₃ =>
          split
          next h₄ => exact check_nn hc.1.2 hr (not_lt.mp h₃) h₄ hn hd
          next h₄ => exact check_nn hc.2 hr (not_lt.mp h₄) hu hn hd
  rw [piece,eval_add,eval_single,hf,residual_eq p q r s hh hv] at he
  apply le_of_mul_le_mul_left _ denom_pos
  unfold face
  linarith only [he]

lemma join_cert (hc : joinOK j p q x y cs)
    (hr : Window j r) (hd : (divisor j:ℝ)*h^2 ≤ 1) :
    Ordered (height j) (poly p q r h) (poly x y r h) := by
  intro s hs hs'
  unfold joinOK fits at hc
  have he := check_nn hc hr (z := s^2) (by push_cast; positivity)
    (by push_cast; exact hs') (sq_nonneg h) hd
  rw [eval_add,eval_scale] at he
  simp only [Int.cast_neg,Int.cast_one,eval,val,mul_zero,add_zero] at he
  unfold poly inner
  apply div_le_div_of_nonneg_right _ denom_pos.le
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) hs

theorem certified {ci cj ck : List ℤ}
    (hg : ∀ r z, row r z g = denom * (gain u w z r - 1/2))
    (hv : ∀ r z d, eval r z d v = denom * target j u r d)
    (ho : ∀ r z d, eval r z d o = denom * surplus j u r d)
    (ha : ∀ r z, row r z a = denom * penalty j r (7/20*u*z))
    (hb : ∀ r z, row r z b = denom * penalty j r (7/20*u))
    (hf : ∀ i r z, row r z (f i) = denom * line j i r (7/20*u*z))
    (hi : centerOK j p q g a b v ci)
    (hm : middleOK j x y v f)
    (hj : joinOK j p q x y cj)
    (hk : tailOK j (cuts j).edge x y o ck)
    (hr : Window j r) (hh : 0 < h) (hd : (divisor j:ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier j u w r h F G H := by
  have ht := tail_cert ho hk hr hh hd
  exact ⟨poly p q r h,poly x y r h,outer j u r h,poly_neg _ _ _ _,poly_neg _ _ _ _,
    tail_neg _ _,center_cert hg hv ha hb hi hr hh hd,middle_cert hv hf hm hr hh hd,
    ht.2,join_cert hj hr hd,ht.1⟩

theorem flat_certified {ci ck : List ℤ}
    (hg : ∀ r z, row r z g = denom * (gain u w z r - 1/2))
    (hv : ∀ r z d, eval r z d v = denom * target j u r d)
    (ho : ∀ r z d, eval r z d o = denom * surplus j u r d)
    (hz : ∀ r t, penalty j r t = 0)
    (he : ∀ i r s, line j i r s = roof j r)
    (hi : centerOK j p q g [] [] v ci)
    (hk : tailOK j (height j) p q o ck)
    (hr : Window j r) (hh : 0 < h) (hd : (divisor j:ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier j u w r h F G H := by
  have ht := tail_cert ho hk hr hh hd
  refine ⟨poly p q r h,outer j u r h,outer j u r h,poly_neg _ _ _ _,tail_neg _ _,tail_neg _ _,
    center_cert hg hv ?_ ?_ hi hr hh hd,?_,ht.2,ht.1,fun _ _ _ => le_rfl⟩
  · simp [row,val,hz]
  · simp [row,val,hz]
  intro s _ _
  rw [face,he]
  exact ht.2 s

end
end Solution.Field.Stein.Cert
