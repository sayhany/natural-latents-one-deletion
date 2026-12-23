import Solution.Field.Stein.Arrays

/-!
# Checking matrices of polynomial coefficients

Test the z interval [a/10,b/10) by substituting (a+bt)/(10+10t).
Each coefficient after clearing denominators must be a nonnegative
quadratic on the given range of r. The test in Dd uses scaled prefix sums.
-/

namespace Solution.Field.Stein.Cert
noncomputable section

open CheckPoly

def globalTest (v : Triple) :=
  decide (0 ≤ v.1) && decide (0 ≤ v.2.2) && decide (v.2.1^2 ≤ 4*v.1*v.2.2)

lemma globalTest_nn {v : Triple} (h : globalTest v) (r : ℝ) : 0 ≤ value r v := by
  obtain ⟨a,b,c⟩ := v
  simp only [globalTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : (0:ℝ) ≤ a := by exact_mod_cast h.1.1
  have hc : (0:ℝ) ≤ c := by exact_mod_cast h.1.2
  have hb : (b:ℝ)^2 ≤ 4*a*c := by exact_mod_cast h.2
  rw [value]
  rcases hc.eq_or_lt with he|he
  · rw [← he] at hb ⊢
    have : (b:ℝ) = 0 := by nlinarith only [hb]
    simpa [this] using ha
  apply nonneg_of_mul_nonneg_left _ he
  nlinarith only [sq_nonneg ((b:ℝ) + 2*r*c),hb]

/-- Nonnegativity on a bounded interval in thousandths. A quadratic with
its minimum in the interior passes the global test. Otherwise a change
of variables to the interval gives nonnegative coefficients. -/
def crossTerm (l h : ℤ) (v : Triple) :=
  2*1000^2*v.1 + (l+h)*1000*v.2.1 + 2*l*h*v.2.2

def passesOn (l h : ℤ) (v : Triple) :=
  globalTest v || (decide (0 ≤ crossTerm l l v) &&
    decide (0 ≤ crossTerm l h v) && decide (0 ≤ crossTerm h h v))

def Inside (l h : ℤ) (r : ℝ) := l < h ∧ (l:ℝ) ≤ 1000*r ∧ 1000*r ≤ (h:ℝ)

lemma passesOn_nn {v : Triple} {l h : ℤ} {r : ℝ} (hr : Inside l h r)
    (hv : passesOn l h v) : 0 ≤ value r v := by
  rcases Bool.or_eq_true_iff.mp hv with hg|hc
  · exact globalTest_nn hg r
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  have he : (0:ℝ) < h - (l:ℝ) := sub_pos.mpr (by exact_mod_cast hr.1)
  have hx : 0 ≤ (h:ℝ)-1000*r := sub_nonneg.mpr hr.2.2
  have hy : 0 ≤ 1000*r-(l:ℝ) := sub_nonneg.mpr hr.2.1
  have hp : 0 ≤ (crossTerm l l v : ℝ)*((h:ℝ)-1000*r)^2 +
      2*(crossTerm l h v : ℝ)*(h-1000*r)*(1000*r-l) +
      (crossTerm h h v : ℝ)*(1000*r-l)^2 := by
    have h₁ : (0:ℝ) ≤ crossTerm l l v := by exact_mod_cast hc.1.1
    have h₂ : (0:ℝ) ≤ crossTerm l h v := by exact_mod_cast hc.1.2
    have h₃ : (0:ℝ) ≤ crossTerm h h v := by exact_mod_cast hc.2
    positivity
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℝ) < 2000000*(h-(l:ℝ))^2)
  unfold crossTerm at hp
  push_cast at hp
  unfold value
  linarith only [hp]

variable {l h : ℤ}
lemma all_nn {p : Row} (hp : p.all (passesOn l h)) {r : ℝ} (hr : Inside l h r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ row r t p := by
  unfold row
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    rw [val]
    exact add_nonneg (passesOn_nn hr hp.1) (mul_nonneg ht (ih hp.2))

def lin (a b : ℤ) (p : Row) : Row :=
  addR (mulR a p) ((0,0,0) :: mulR b p)

lemma row_lin (a b : ℤ) (r t : ℝ) (p : Row) :
    row r t (lin a b p) = (a + b*t) * row r t p := by
  rw [lin,row_add,row_mul,
    show ∀ q, row r t ((0,0,0) :: q) = t*row r t q by simp [row,val,value], row_mul]
  ring

def raise (v : Triple) : ℕ → Row
  | 0 => [v]
  | n+1 => lin 10 10 (raise v n)

lemma row_raise (v : Triple) (n : ℕ) (r t : ℝ) :
    row r t (raise v n) = (10 + 10*t)^n * value r v := by
  induction n with
  | zero => simp [raise,row,val]
  | succ n ih =>
    rw [raise,row_lin,ih,pow_succ]
    push_cast
    ring

def transform (a b : ℤ) : Row → Row
  | [] => []
  | v :: p => addR (raise v (p.length+1)) (lin a b (transform a b p))

lemma row_transform (a b : ℤ) (p : Row) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    row r t (transform a b p) =
      (10 + 10*t)^p.length * row r ((a+b*t)/(10+10*t)) p := by
  have : 0 < 10 + 10*t := by positivity
  induction p with
  | nil => simp [transform,row,val]
  | cons v p ih =>
    rw [transform,row_add,row_raise,row_lin,ih,List.length_cons,pow_succ]
    unfold row
    rw [val]
    field_simp

lemma segment_nn {a b : ℤ} {p : Row} (hp : (transform a b p).all (passesOn l h)) {r : ℝ} (hr : Inside l h r)
    {z : ℝ} (ha : a ≤ 10*z) (hb : 10*z < b) : 0 ≤ row r z p := by
  let t := (10*z-a)/(b-10*z)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  have he : (a+b*t)/(10+10*t) = z := by
    rw [div_eq_iff (by positivity)]
    have hv : t * (b-10*z) = 10*z-a := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
    linarith only [hv]
  have hh := all_nn hp hr ht
  rw [row_transform a b p r ht,he] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

def intervals (l h : ℤ) (p : Row) (b : ℤ) : ℤ → List ℤ → Bool
  | a, [] => (transform a b p).all (passesOn l h)
  | a, c :: cs => (transform a c p).all (passesOn l h) && intervals l h p b c cs

lemma intervals_nn {p : Row} {a b : ℤ} {cs : List ℤ} (hp : intervals l h p b a cs) {r : ℝ} (hr : Inside l h r)
    {z : ℝ} (ha : a ≤ 10*z) (hb : 10*z < b) : 0 ≤ row r z p := by
  induction cs generalizing a with
  | nil => exact segment_nn hp hr ha hb
  | cons c cs ih =>
    rw [intervals,Bool.and_eq_true] at hp
    rcases lt_or_ge (10*z) c with h|h
    · exact segment_nn hp.1 hr ha h
    exact ih hp.2 h

variable {D a b : ℤ}

def test (l h D a b : ℤ) (cs : List ℤ) : Row → Grid → Bool
  | v, [] => intervals l h v b a cs
  | v, p :: ps => intervals l h v b a cs && test l h D a b cs (addR (mulR D v) p) ps

lemma test_nn {cs : List ℤ} {v : Row} {g : Grid} (hsum : test l h D a b cs v g) {r : ℝ}
    (hr : Inside l h r) {z d : ℝ} (hz : a ≤ 10*z) (hz' : 10*z < b) (hd : 0 ≤ d)
    (hd' : (D:ℝ)*d ≤ 1) : 0 ≤ eval r z d (v :: g) := by
  have hs (p : Row) (ht : intervals l h p b a cs) : 0 ≤ row r z p :=
    intervals_nn ht hr hz hz'
  induction g generalizing v with
  | nil => simpa [eval,val] using hs v hsum
  | cons p ps ih =>
    rw [test,Bool.and_eq_true] at hsum
    have he := ih hsum.2
    simp only [eval,val,row_add,row_mul] at he ⊢
    linarith only [mul_nonneg hd he,mul_nonneg (sub_nonneg.mpr hd') (hs v hsum.1)]

def check (l h D a b : ℤ) (cs : List ℤ) : Grid → Bool
  | [] => true
  | p :: ps => test l h D a b cs p ps

lemma check_nn {cs : List ℤ} {p : Grid} (hh : check l h D a b cs p) {r : ℝ}
    (hr : Inside l h r) {z d : ℝ} (hz : a ≤ 10*z) (hz' : 10*z < b) (hd : 0 ≤ d)
    (hd' : (D:ℝ)*d ≤ 1) : 0 ≤ eval r z d p := by
  cases p with
  | nil => simp [eval,val]
  | cons p ps => exact test_nn hh hr hz hz' hd hd'

end
end Solution.Field.Stein.Cert
