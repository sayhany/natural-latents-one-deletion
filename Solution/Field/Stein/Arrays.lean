import Solution.Field.CheckPoly

/-!
# Exact polynomial arithmetic for the walk estimate

A triple represents a quadratic in r, a row a polynomial in z with
quadratic coefficients, and a grid a polynomial in d with rows for
coefficients. Only addition, scaling and shifts are needed.
-/

namespace Solution.Field.Stein.Cert
noncomputable section

open CheckPoly

abbrev Triple := ℤ × ℤ × ℤ
abbrev Row := List Triple
abbrev Grid := List Row

def value (r : ℝ) (v : Triple) := v.1 + r * (v.2.1 + r * v.2.2)
def row (r z : ℝ) := val (value r) z
def eval (r z d : ℝ) := val (row r z) d

def sumWith {α : Type} (op : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => op a b :: sumWith op p q

lemma sumWith_val {α : Type} {op : α → α → α} {f : α → ℝ}
    (hop : ∀ a b, f (op a b) = f a + f b) (x : ℝ) (p q : List α) :
    val f x (sumWith op p q) = val f x p + val f x q := by
  induction p generalizing q with
  | nil => simp [sumWith,val]
  | cons v p ih =>
    cases q with
    | nil => simp [sumWith,val]
    | cons w q =>
      rw [sumWith,val,val,val,hop,ih]
      ring

lemma map_val {α : Type} {g : α → α} {f : α → ℝ} {a : ℝ}
    (hg : ∀ b, f (g b) = a * f b) (x : ℝ) (p : List α) :
    val f x (p.map g) = a * val f x p := by
  induction p with
  | nil => simp [val]
  | cons v p ih =>
    rw [List.map_cons,val,val,hg,ih]
    ring

def addT (v w : Triple) : Triple := (v.1+w.1,v.2.1+w.2.1,v.2.2+w.2.2)
def mulT (m : ℤ) (v : Triple) : Triple := (m*v.1,m*v.2.1,m*v.2.2)

def addR : Row → Row → Row := sumWith addT
def mulR (m : ℤ) (p : Row) := p.map (mulT m)
def add : Grid → Grid → Grid := sumWith addR
def scale (m : ℤ) (p : Grid) := p.map (mulR m)
def nextZ (p : Grid) := p.map ((0,0,0) :: ·)
def nextD (p : Grid) : Grid := [] :: p

variable (r z d : ℝ)

lemma value_add (v w : Triple) : value r (addT v w) = value r v + value r w := by
  simp only [value,addT,Int.cast_add]
  ring

lemma value_mul (m : ℤ) (v : Triple) : value r (mulT m v) = m * value r v := by
  simp only [value,mulT,Int.cast_mul]
  ring

lemma row_add (p q : Row) : row r z (addR p q) = row r z p + row r z q :=
  sumWith_val (value_add r) z p q

lemma row_mul (m : ℤ) (p : Row) : row r z (mulR m p) = m * row r z p :=
  map_val (value_mul r m) z p

lemma eval_add (p q : Grid) : eval r z d (add p q) = eval r z d p + eval r z d q :=
  sumWith_val (row_add r z) d p q

lemma eval_scale (m : ℤ) (p : Grid) : eval r z d (scale m p) = m * eval r z d p :=
  map_val (row_mul r z m) d p

lemma eval_nextZ (p : Grid) : eval r z d (nextZ p) = z * eval r z d p :=
  map_val (fun b => by simp [row,val,value]) d p

lemma eval_nextD (p : Grid) : eval r z d (nextD p) = d * eval r z d p := by
  simp [eval,nextD,row,val]

end
end Solution.Field.Stein.Cert
