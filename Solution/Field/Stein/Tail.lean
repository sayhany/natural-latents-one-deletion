import Solution.Field.Stein.Walk

/-!
# A tail estimate

The sixth convergent of the continued fraction with partial numerators
i (1 + i h²) is a lower estimate for the discrete Mills ratio. We only
need the sign of its residual in the difference equation. It follows
by a polynomial identity after clearing two positive denominators.
-/

namespace Solution.Field.Stein
open stoch_to_det Signals Finset Real
noncomputable section

def top (z d : ℝ) :=
  z^2 + (14+54*d)*z + 33 + 238*d + 389*d^2

def bot (z d : ℝ) :=
  z^3 + (15+55*d)*z^2 + (45+300*d+439*d^2)*z + 15 + 135*d + 345*d^2 + 225*d^3

lemma bot_pos (y h : ℝ) : 0 < bot (y^2) (h^2) := by
  unfold bot
  positivity

def tail (h b y : ℝ) := b * (y * top (y^2) (h^2) / bot (y^2) (h^2))

lemma tail_neg (h b y : ℝ) : tail h b (-y) = -tail h b y := by simp [tail, neg_div]

set_option maxHeartbeats 1400000 in
lemma tail_residual (h y : ℝ) :
    (1-h*y) * ((y+h) * top ((y+h)^2) (h^2)) * bot ((y-h)^2) (h^2) -
    (1+h*y) * ((y-h) * top ((y-h)^2) (h^2)) * bot ((y+h)^2) (h^2) +
    2*h * bot ((y+h)^2) (h^2) * bot ((y-h)^2) (h^2) =
      1440*h*(1+h^2)*(1+2*h^2)*(1+3*h^2)*(1+4*h^2)*(1+5*h^2)*(1+6*h^2) := by
  unfold top bot
  ring

lemma tail_bound {h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (y : ℝ) :
    -b ≤ diff h (tail h b) y := by
  have h₁ := bot_pos (y+h) h
  have h₂ := bot_pos (y-h) h
  have ht : 0 ≤ 1440*h*(1+h^2)*(1+2*h^2)*(1+3*h^2)*(1+4*h^2)*(1+5*h^2)*(1+6*h^2) :=
    by positivity
  rw [← tail_residual h y] at ht
  unfold diff tail
  field_simp
  linarith only [mul_nonneg hb ht]

end
end Solution.Field.Stein
