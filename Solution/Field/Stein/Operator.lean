import Solution.Field.Stein.Arrays
import Solution.Field.Stein.Tail

/-!
# Computing the difference of an odd polynomial

Separate y+h times a polynomial in (y+h)² into a multiple of y
and a multiple of h. Both coefficients are polynomials in y² and
h², so changing h to −h gives the expansion for the other endpoint.
-/

namespace Solution.Field.Stein.Cert
noncomputable section

open CheckPoly

def expand : Row → Grid × Grid
  | [] => ([],[])
  | a :: p =>
    let v := expand p
    (add [[a]] (add (add (nextZ v.1) (nextD v.1)) (scale 2 (nextD v.2))),
     add [[a]] (add (add (nextZ v.2) (nextD v.2)) (scale 2 (nextZ v.1))))

lemma expand_eq (p : Row) (r y h : ℝ) :
    (y+h) * row r ((y+h)^2) p =
      y * eval r (y^2) (h^2) (expand p).1 + h * eval r (y^2) (h^2) (expand p).2 := by
  induction p with
  | nil => simp [expand,eval,row,val]
  | cons a p ih =>
    have he : ∀ z d, eval r z d [[a]] = value r a := by simp [eval,row,val]
    have hv : ∀ z, row r z (a :: p) = value r a + z * row r z p := by intros; rfl
    simp only [expand,eval_add,eval_nextZ,eval_nextD,eval_scale,he,hv,Int.cast_ofNat]
    linear_combination (y+h)^2 * ih

def applyDiff (p : Row) := add (expand p).2 (scale (-1) (nextZ (expand p).1))

lemma eval_applyDiff (p : Row) (r y h : ℝ) :
    (1-h*y)*((y+h) * row r ((y+h)^2) p) -
      (1+h*y)*((y-h) * row r ((y-h)^2) p) =
      2*h * eval r (y^2) (h^2) (applyDiff p) := by
  have hm := expand_eq p r y (-h)
  rw [neg_sq, ← sub_eq_add_neg] at hm
  rw [expand_eq, hm, applyDiff, eval_add, eval_scale, eval_nextZ]
  push_cast
  ring

def inner (p q : Row) (r d k y : ℝ) :=
  y * (row r (y^2) p + d * row r (y^2) q) / k

def op (p q : Row) := add (applyDiff p) (nextD (applyDiff q))

lemma op_eq (p q : Row) (r y : ℝ) {k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    k * diff h (inner p q r (h^2) k) y = eval r (y^2) (h^2) (op p q) := by
  rw [op, eval_add, eval_nextD,diff,inner,inner]
  field_simp
  linear_combination eval_applyDiff p r y h + h^2 * eval_applyDiff q r y h

def mulTop (p : Grid) :=
  add (add (scale 33 p) (add (scale 238 (nextD p)) (scale 389 (nextD (nextD p)))))
    (nextZ (add (scale 14 p) (add (scale 54 (nextD p)) (nextZ p))))

def mulBot (p : Grid) :=
  add (add (scale 15 p) (add (scale 135 (nextD p))
    (add (scale 345 (nextD (nextD p))) (scale 225 (nextD (nextD (nextD p)))))))
    (nextZ (add (add (scale 45 p)
      (add (scale 300 (nextD p)) (scale 439 (nextD (nextD p)))))
      (nextZ (add (scale 15 p) (add (scale 55 (nextD p)) (nextZ p))))))

lemma eval_top (p : Grid) (r z d : ℝ) :
    eval r z d (mulTop p) = top z d * eval r z d p := by
  simp only [mulTop,eval_add,eval_nextZ,eval_nextD,eval_scale,top,Int.cast_ofNat]
  ring

lemma eval_bot (p : Grid) (r z d : ℝ) :
    eval r z d (mulBot p) = bot z d * eval r z d p := by
  simp only [mulBot,eval_add,eval_nextZ,eval_nextD,eval_scale,bot,Int.cast_ofNat]
  ring

def cross (p q : Row) (v : Grid) := add (mulTop v) (scale (-1) (mulBot [p,q]))

lemma cross_eq (p q : Row) (v : Grid) (r z d : ℝ) :
    eval r z d (cross p q v) =
      top z d * eval r z d v - bot z d * (row r z p + d * row r z q) := by
  rw [cross,eval_add,eval_scale,eval_top,eval_bot]
  simp only [eval,val,mul_zero,add_zero,Int.cast_neg,Int.cast_one]
  ring

end
end Solution.Field.Stein.Cert
