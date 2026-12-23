import Solution.Field.Curve

/-!
# Quartic corrections on seven variance intervals

The columns give the endpoints, the coefficients of the quartic,
the two slopes in the curvature estimate, and the reference value
of the free fraction for the polynomial majorant.
-/

namespace Solution.Field
open Real
noncomputable section

inductive Band
  | slim
  | light
  | mid
  | upper
  | heavy
  | large
  | last

structure Rates where
  lo : ℝ
  hi : ℝ
  a : ℝ
  b : ℝ
  tilt : ℝ
  inc : ℝ
  ref : ℝ

def Band.rates : Band → Rates
  | .slim => ⟨0,1/50,9/25,6,67/125,21/50,19/20⟩
  | .light => ⟨1/50,1/25,37/100,37/18,67/125,21/50,24/25⟩
  | .mid => ⟨1/25,3/50,9/25,6/5,67/125,21/50,24/25⟩
  | .upper => ⟨3/50,9/100,17/50,34/45,67/125,21/50,24/25⟩
  | .heavy => ⟨9/100,7/50,13/40,65/138,67/125,21/50,24/25⟩
  | .large => ⟨7/50,1/5,3/10,5/17,1/2,8/25,24/25⟩
  | .last => ⟨1/5,13/50,51/200,17/92,7/20,1/5,24/25⟩

def bonus (a b v : ℝ) := a*v^2-b*v^4

def Band.fee (j : Band) (v : ℝ) := bonus j.rates.a j.rates.b v

def Band.gain (j : Band) := j.rates.a * j.rates.lo - 3*j.rates.b * j.rates.lo^2

def Band.maximum (j : Band) := j.rates.a^2 / (4*j.rates.b)

def curvature (r : ℝ) := 201/1000 + 67/125*r

def Band.line (j : Band) (r t : ℝ) :=
  curvature (-(21/100)) + j.rates.tilt*(r+21/100) + j.rates.inc*t

def Band.penalty (j : Band) (r t : ℝ) := (j.line r t - j.rates.a)^2 / (4*j.rates.b)

lemma Band.pos (j : Band) : 0 < j.rates.b ∧ j.rates.a ≤ 37/100 := by
  cases j <;> norm_num [rates]

lemma Band.quad (j : Band) (v : ℝ) : j.fee v ≤ j.maximum := by
  rw [maximum,le_div_iff₀ (mul_pos (by norm_num) j.pos.1),fee,bonus]
  linarith only [sq_nonneg (j.rates.a-2*j.rates.b*v^2)]

lemma Band.max_bounds (j : Band) : 0 ≤ j.maximum ∧ j.maximum ≤ 1/10 := by
  cases j <;> norm_num [maximum,rates]

lemma Band.penalty_nn (j : Band) (r t : ℝ) : 0 ≤ j.penalty r t :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) j.pos.1.le)

lemma Band.line_le (j : Band) {r t : ℝ} (hr : -(21/100) ≤ r) (ht : 0 ≤ t) :
    j.line r t ≤ curvature r + 21/50*t := by
  cases j <;> simp only [line,curvature,rates] <;> linarith only [hr,ht]

lemma Band.fee_le (j : Band) {r t : ℝ} (hr : -(21/100) ≤ r) (ht : 0 ≤ t) (v : ℝ) :
    j.fee v - j.penalty r t ≤ (curvature r+21/50*t)*v^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (j.line_le hr ht) (sq_nonneg v))
  rw [sub_le_comm,penalty,le_div_iff₀ (mul_pos (by norm_num) j.pos.1),fee,bonus]
  linarith only [sq_nonneg (j.line r t-j.rates.a+2*j.rates.b*v^2)]

inductive Side
  | flat
  | first
  | second
  | third
  | fourth

def Side.slope : Side → ℝ
  | .flat => 0
  | .first => 17/100
  | .second => 7/20
  | .third => 29/50
  | .fourth => 21/25

lemma Side.bounds (i : Side) : 0 ≤ i.slope ∧ i.slope ≤ 21/25 := by
  cases i <;> norm_num [slope]

def Band.intercept : Band → Side → ℝ
  | j, .flat => 1/2-j.maximum
  | .slim, .first => 1737/4000
  | .slim, .second => 32177/100000
  | .slim, .third => 12757/100000
  | .slim, .fourth => -14353/100000
  | .light, .first => 40073/100000
  | .light, .second => 26251/100000
  | .light, .third => 3257/100000
  | .light, .fourth => -28217/100000
  | .mid, .first => 37501/100000
  | .mid, .second => 21919/100000
  | .mid, .third => -3499/100000
  | .mid, .fourth => -37913/100000
  | .upper, .first => 34829/100000
  | .upper, .second => 8733/50000
  | .upper, .third => -1301/12500
  | .upper, .fourth => -11951/25000
  | .heavy, .first => 31063/100000
  | .heavy, .second => 5727/50000
  | .heavy, .third => -9743/50000
  | .heavy, .fourth => -30289/50000
  | .large, .first => 26771/100000
  | .large, .second => 287/6250
  | .large, .third => -1867/6250
  | .large, .fourth => -75221/100000
  | .last, .first => 23463/100000
  | .last, .second => -1309/100000
  | .last, .third => -1577/4000
  | .last, .fourth => -89273/100000

def Band.support (j : Band) (i : Side) (r s : ℝ) :=
  j.intercept i + i.slope * (s+r-2/5-2/3*r^2)

end
end Solution.Field
