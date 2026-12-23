import Solution.Field.Flip

/-!
# Influence of a single spin

Under the two-layer law, changing one spin changes the conditional
probability at each other site by at most m g². Use a mixed second
difference of log cosh and the derivative bound for the logistic map.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n m : ℕ} {g : ℝ} {p : Cube n → ℝ}

lemma tanh_mono : Monotone tanh :=
  monotone_of_hasDerivAt_nonneg dtanh
    (show 0 ≤ fun y => 1 / cosh y ^ 2 from fun _ => div_nonneg zero_le_one (sq_nonneg _))

lemma second_diff (x t : ℝ) :
    0 ≤ log (cosh (x+t)) + log (cosh (x-t)) - 2*log (cosh x) ∧
    log (cosh (x+t)) + log (cosh (x-t)) - 2*log (cosh x) ≤ t^2 := by
  constructor
  · linarith only [tangent dlogcosh tanh_mono x (x+t), tangent dlogcosh tanh_mono x (x-t)]
  · linarith only [upper_logcosh x (x+t), upper_logcosh x (x-t)]

lemma mixed_diff (x g : ℝ) (a b : Bit) :
    |log (cosh (g*x)) - log (cosh (g*(x-2*spin a))) -
      (log (cosh (g*(x-2*spin b))) - log (cosh (g*(x-2*spin b-2*spin a))))| ≤ 4*g^2 := by
  let s := g*(x-spin a-spin b)
  let u := g*(spin a+spin b)
  let v := g*(spin b-spin a)
  have hu : u^2 ≤ 4*g^2 := by
    unfold u
    fin_cases a <;> fin_cases b <;> norm_num [spin] <;> nlinarith [sq_nonneg g]
  have hv : v^2 ≤ 4*g^2 := by
    unfold v
    fin_cases a <;> fin_cases b <;> norm_num [spin] <;> nlinarith [sq_nonneg g]
  have h₁ := second_diff s u
  have h₂ := second_diff s v
  rw [show s+u = g*x by unfold s u; ring,
    show s-u = g*(x-2*spin b-2*spin a) by unfold s u; ring] at h₁
  rw [show s+v = g*(x-2*spin a) by unfold s v; ring,
    show s-v = g*(x-2*spin b) by unfold s v; ring] at h₂
  exact abs_le.mpr (by constructor <;> linarith only [hu,hv,h₁.1,h₁.2,h₂.1,h₂.2])

lemma logistic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tanh ((log a - log b)/2) = 2*(a/(a+b)) - 1 := by
  let t := (log a - log b)/2
  have ht : exp t ^ 2 = a/b := by
    rw [sq, ← exp_add, show t+t=log a-log b by unfold t; ring, exp_sub, exp_log ha, exp_log hb]
  change tanh t = _
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  field_simp
  field_simp at ht
  linarith only [ht]

lemma ratio_diff {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    4 * |a/(a+b) - c/(c+d)| ≤ |log a - log b - (log c - log d)| := by
  let x := (log a - log b)/2
  let y := (log c - log d)/2
  have he : |tanh x - tanh y| ≤ |x-y| := by
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (tanh_mono h)), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [mono_tail h]
    rw [abs_of_nonneg (sub_nonneg.mpr (tanh_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mono_tail h]
  unfold x y at he
  rw [logistic ha hb, logistic hc hd, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
    ← sub_div, abs_div, abs_of_pos zero_lt_two] at he
  linarith only [he]

def stay (p : Cube n → ℝ) (i : Fin n) (x : Cube n) := p x / (p x + p (turn i x))

def Influence (p : Cube n → ℝ) := ∀ (i j : Fin n), i ≠ j → ∀ x,
  (n:ℝ) * |stay p i x - stay p i (turn j x)| ≤ 7/10

theorem source_influence (h : 10 * n * m * g^2 = 7) : Influence (source n m g) := by
  intro i j hij x
  have hr := ratio_diff (source_pos m g x) (source_pos m g (turn i x))
    (source_pos m g (turn j x)) (source_pos m g (turn i (turn j x)))
  have hd := mixed_diff (totalSpin x) g (x i) (x j)
  simp only [log_source, total_turn, show turn j x i = x i by simp [turn,hij],
    sub_sub_sub_cancel_right, ← mul_sub, add_sub_add_left_eq_sub] at hr
  rw [abs_mul (m:ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at hr
  unfold stay
  linarith only [h, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ (n:ℝ)*m by positivity)]

end
end Solution.Field
