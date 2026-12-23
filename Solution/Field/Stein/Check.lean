import Solution.Field.Stein.Intervals
import Solution.Field.Stein.Operator
import Solution.Field.Stein.Barrier

/-!
# Reducing the center and tail estimates to integer arithmetic

Each test polynomial is specified by two rows. The second row is
multiplied by the squared walk step. A grid stores one row per
power of that step. All coefficients use a common denominator.
-/

namespace Solution.Field.Stein.Cert
noncomputable section

open CheckPoly

def denom : ℝ := 3327863685120000000000000000000000000000000000000000000000000

lemma denom_pos : 0 < denom := by norm_num [denom]

def fits (j : Regime) := check (leftEnd j) (rightEnd j) (divisor j)

def poly (p q : Row) (r h : ℝ) := inner p q r (h^2) denom

def surplus (j : Regime) (u r d : ℝ) := roof j r - target j u r d

def outer (j : Regime) (u r h : ℝ) := tail h (surplus j u r (h^2))

def residual (p q : Row) (v : Grid) := add (op p q) (scale (-1) v)

def centerGrid (p q g a : Row) (v : Grid) :=
  add (residual p q v) (scale (-1) [addR g a])

def centerOK (j : Regime) (p q g a b : Row) (v : Grid) (cs : List ℤ) :=
  fits j 0 10 [] (centerGrid p q g a v) &&
  fits j 10 (height j) cs (centerGrid p q g b v)

def tailOK (j : Regime) (l : ℤ) (p q : Row) (o : Grid) (cs : List ℤ) :=
  fits j 0 (l+22) cs (cross p q o) && fits j 0 1 [] o

variable {j : Regime} {u w r h : ℝ} {p q g a b : Row} {v o : Grid} {cs : List ℤ}

lemma poly_neg (p q : Row) (r h : ℝ) : Reflects (poly p q r h) := by
  intro s
  rw [poly,inner,inner,neg_sq]
  ring

lemma eval_single (p : Row) (r z d : ℝ) : eval r z d [p] = row r z p := by
  simp [eval,val]

lemma residual_eq (p q : Row) (r y : ℝ) (hh : 0 < h)
    (hv : ∀ r z d, eval r z d v = denom * target j u r d) :
    eval r (y^2) (h^2) (residual p q v) =
      denom * (diff h (poly p q r h) y - target j u r (h^2)) := by
  rw [residual,eval_add,eval_scale,hv,Int.cast_neg,Int.cast_one,poly,← op_eq p q r y denom_pos hh]
  ring

theorem center_cert
    (hg : ∀ r z, row r z g = denom * (gain u w z r - 1/2))
    (hv : ∀ r z d, eval r z d v = denom * target j u r d)
    (ha : ∀ r z, row r z a = denom * penalty j r (7/20*u*z))
    (hb : ∀ r z, row r z b = denom * penalty j r (7/20*u))
    (hc : centerOK j p q g a b v cs)
    (hr : Window j r) (hh : 0 < h) (hd : (divisor j:ℝ)*h^2 ≤ 1)
    (y : ℝ) (hy : 10*y^2 < height j) :
    target j u r (h^2) - 1/2 + gain u w (y^2) r + debit j u (y^2) r ≤
      diff h (poly p q r h) y := by
  rw [centerOK,Bool.and_eq_true] at hc
  unfold debit
  apply le_of_mul_le_mul_left _ denom_pos
  rcases lt_or_ge (y^2) 1 with hl|hl
  · have he := check_nn hc.1 hr (z := y^2) (by push_cast; positivity)
      (by push_cast; linarith only [hl]) (sq_nonneg h) hd
    rw [centerGrid,eval_add,eval_scale,eval_single,row_add,hg,ha,
      residual_eq p q r y hh hv,Int.cast_neg,Int.cast_one] at he
    rw [min_eq_left hl.le]
    linarith only [he]
  have he := check_nn hc.2 hr (z := y^2) (by push_cast; linarith only [hl]) hy (sq_nonneg h) hd
  rw [centerGrid,eval_add,eval_scale,eval_single,row_add,hg,hb,
    residual_eq p q r y hh hv,Int.cast_neg,Int.cast_one] at he
  rw [min_eq_right hl,mul_one]
  linarith only [he]

lemma tail_cert {l : ℤ}
    (ho : ∀ r z d, eval r z d o = denom * surplus j u r d)
    (hc : tailOK j l p q o cs)
    (hr : Window j r) (hh : 0 < h) (hd : (divisor j:ℝ)*h^2 ≤ 1) :
    Ordered l (poly p q r h) (outer j u r h) ∧
    ∀ y, target j u r (h^2) ≤ roof j r + diff h (outer j u r h) y := by
  rw [tailOK,Bool.and_eq_true] at hc
  constructor
  · intro s hs hs'
    have he := check_nn hc.1 hr (z := s^2) (by push_cast; positivity)
      (by push_cast; exact hs') (sq_nonneg h) hd
    rw [cross_eq,ho] at he
    have hk := denom_pos
    have hq := bot_pos s h
    rw [poly,inner,outer,tail]
    field_simp
    linarith only [mul_nonneg hs he]
  intro y
  have he := check_nn hc.2 hr (z := 0) (by norm_num) (by norm_num) (sq_nonneg h) hd
  rw [ho] at he
  have hs := tail_bound hh (nonneg_of_mul_nonneg_right he denom_pos) y
  unfold outer surplus at *
  linarith only [hs]

end
end Solution.Field.Stein.Cert
