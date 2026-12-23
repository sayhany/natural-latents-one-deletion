import Solution.Field.Scalar

/-!
# Checking integer polynomials on intervals

Horner evaluation at a point of [0,1] preserves a lower bound on
every coefficient, with negative contributions kept in full and
positive higher terms dropped. Applying this rule in succession
gives a test for boxes. A change of variable handles smaller intervals.
-/

namespace Solution.Field.CheckPoly

noncomputable section

def val {α : Type} (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: p => f a + x * val f x p

def low {α : Type} (f : α → ℤ) : List α → ℤ
  | [] => 0
  | a :: p => f a + min 0 (low f p)

lemma low_le {α : Type} {f : α → ℝ} {g : α → ℤ} {x : ℝ} (h : ∀ a, (g a : ℝ) ≤ f a)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (p : List α) : (low g p : ℝ) ≤ val f x p := by
  induction p with
  | nil => simp [low, val]
  | cons a p ih =>
    rw [low, Int.cast_add, Int.cast_min, Int.cast_zero, val]
    apply add_le_add (h a)
    have he := mul_le_mul_of_nonneg_left ((min_le_right 0 _).trans ih) hx
    exact le_trans (by simpa only [one_mul] using
      mul_le_mul_of_nonpos_right hx' (min_le_left 0 (low g p : ℝ))) he

def ev (x : ℝ) := val Int.cast x

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

lemma ev_plus (x : ℝ) (p q : List ℤ) : ev x (plus p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [plus, ev, val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, ev, val]
    | cons b q =>
      unfold ev at *
      rw [plus, val, val, val, ih, Int.cast_add]
      ring

def times (b : ℤ) (p : List ℤ) := p.map (b * ·)

lemma ev_times (x : ℝ) (b : ℤ) (p : List ℤ) : ev x (times b p) = b * ev x p := by
  induction p with
  | nil => simp [times, ev, val]
  | cons a p ih =>
    unfold ev times at *
    rw [List.map_cons, val, val, Int.cast_mul, ih]
    ring

def changeVar (a b d : ℤ) : List ℤ → List ℤ
  | [] => []
  | v :: p =>
    let q := changeVar a b d p
    plus [d ^ (p.length+1) * v] (plus (times a q) (0 :: times b q))

lemma ev_changeVar {a b d : ℤ} (hd : 0 < d) (x : ℝ) (p : List ℤ) :
    ev x (changeVar a b d p) = (d : ℝ)^p.length * ev ((a+b*x)/d) p := by
  induction p with
  | nil => simp [changeVar, ev, val]
  | cons v p ih =>
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    rw [changeVar, List.length_cons, ev_plus, ev_plus, ev_times,
      show ∀ q, ev x (0 :: q) = x * ev x q by simp [ev,val],
      ev_times, ih, show ev x [d^(p.length+1)*v] = (d:ℝ)^(p.length+1)*v by simp [ev,val]]
    unfold ev
    rw [val, pow_succ]
    field_simp

end
end Solution.Field.CheckPoly
