import Solution.Field.Regimes
import Solution.Field.Stein.Intervals

/-!
# Intervals for the walk estimates

A mask with few free coordinates uses the unconditional estimate.
For the other masks the same five slopes work in every variance
band. The breakpoints choose which line to use at a given squared
walk position and are identical at both interpolation endpoints.
All interval endpoints for the squared walk are in tenths.
-/

namespace Solution.Field.Stein
open stoch_to_det Signals Finset Real
noncomputable section

def leftEnd : Regime → ℤ
  | .plain | .low => -1000
  | _ => -210

def rightEnd : Regime → ℤ
  | .low => -205
  | _ => 500

def divisor : Regime → ℤ
  | .plain => 7
  | _ => 10

def height : Regime → ℤ
  | .plain => 90
  | _ => 63

structure Cuts where
  one : ℤ
  two : ℤ
  three : ℤ
  four : ℤ
  edge : ℤ

def cuts : Regime → Cuts
  | .part .slim => ⟨21,29,35,41,76⟩
  | .part .light => ⟨25,33,40,46,82⟩
  | .part .mid => ⟨28,36,43,49,86⟩
  | .part .upper => ⟨30,39,46,52,90⟩
  | .part .heavy => ⟨34,42,50,56,95⟩
  | .part .large => ⟨37,46,54,61,101⟩
  | .part .last => ⟨41,50,58,66,107⟩
  | j => ⟨25,35,45,55,height j⟩

def sector (j : Regime) (z : ℝ) :=
  if 10*z < (cuts j).one then Side.flat else
  if 10*z < (cuts j).two then Side.first else
  if 10*z < (cuts j).three then Side.second else
  if 10*z < (cuts j).four then Side.third else Side.fourth

lemma height_limits (j : Regime) : 63 ≤ height j ∧ height j ≤ 90 ∧ height j ≤ (cuts j).edge := by
  cases j
  all_goals first | decide | rename_i b; cases b <;> decide

abbrev Window (j : Regime) := Cert.Inside (leftEnd j) (rightEnd j)

structure Valid (j : Regime) (u c : ℝ) : Prop where
  free : 7/15 ≤ u
  unit : u ≤ 1
  bot : -(24/25)*u ≤ c
  top : c ≤ 0
  applies : Applies j u c

variable {u c : ℝ} {j : Regime}

lemma Valid.nonneg (hc : Valid j u c) : 0 ≤ u := by linarith only [hc.free]

lemma Valid.window (hc : Valid j u c) : Window j (tilt c) := by
  have ha := hc.applies
  have ht := tilt_upper hc.top
  have h₀ : -1 ≤ tilt c := by unfold tilt; linarith only [exp_pos (c+2/5)]
  cases j
  · norm_num [Window,Cert.Inside,leftEnd,rightEnd]
    constructor <;> linarith only [ht,h₀]
  · have hl := tilt_low (show 3/4 ≤ u ∧ c ≤ -(63/100) from ha).2
    norm_num [Window,Cert.Inside,leftEnd,rightEnd]
    constructor <;> linarith only [hl,h₀]
  all_goals
    have hl := (show 3/4 ≤ u ∧ -(63/100) ≤ c from ha).2
    norm_num [Window,Cert.Inside,leftEnd,rightEnd]
    constructor <;> linarith only [tilt_lower hl,ht]

lemma Valid.bounds (hc : Valid j u c) (s : ℝ) :
    3/10 ≤ ceiling j (tilt c) s ∧ roof j (tilt c) ≤ 1 := by
  have ha := hc.applies
  cases j with
  | plain | low => norm_num [ceiling,roof,envelope,line]
  | part b =>
    rw [roof]
    exact ⟨band_floor b _ _,sub_le_self _ b.max_bounds.1⟩
  | wide =>
    have hl := (show 3/4 ≤ u ∧ -(63/100) ≤ c from ha).2
    simp only [ceiling,roof,envelope,line,max_self,min_self,curvature]
    constructor <;> linarith only [tilt_lower hl,tilt_upper hc.top]

lemma Valid.minor (hc : Valid j u c) {s : ℝ} (hs : 0 ≤ s) (hz : c+s ≤ 3/5) :
    loss (c+s) ≤ ceiling j (tilt c) s :=
  (upper_center (by linarith only [hc.unit,hc.bot,hs]) hz).trans (hc.bounds s).1

lemma Valid.far (hc : Valid j u c) {y : ℝ} (hy : ((cuts j).edge:ℝ) ≤ 10*y^2) :
    roof j (tilt c) ≤ envelope j (tilt c) (7/20*u*y^2) := by
  apply le_trans _ (line_le _ .fourth _ _)
  have ha := hc.applies
  cases j with
  | plain | low | wide => exact le_rfl
  | part b =>
    have hn := (show 3/4 ≤ u ∧ -(63/100) ≤ c from ha)
    have hv := mul_le_mul_of_nonneg_right hn.1 (sq_nonneg y)
    have hr := tilt_lower hn.2
    have hr' := tilt_upper hc.top
    have he := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')
    have hl : -(16/25) ≤ tilt c-2/5-2/3*(tilt c)^2 := by linarith only [hr,he]
    rw [line,roof,Band.support,Side.slope]
    cases b <;> norm_num [cuts,Band.intercept,Band.maximum,Band.rates] at hy ⊢ <;>
      linarith only [hl,hv,hy]

end
end Solution.Field.Stein
