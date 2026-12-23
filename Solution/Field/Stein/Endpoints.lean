import Solution.Field.Stein.TableA
import Solution.Field.Stein.TableB
import Solution.Field.Stein.TableC
import Solution.Field.Stein.TableD
import Solution.Field.Stein.Blend

/-!
# Endpoint interpolation

At most three quarters free signs only the basic cap is needed.
For all other masks, the size of the variance and the intercept
determine the two endpoint tests. In both cases use the convex
combination corresponding to the actual fraction of free signs.
-/

namespace Solution.Field.Stein
open stoch_to_det Signals Finset Real
noncomputable section

open Cert

variable {u c r h : ℝ} {j : Regime}

def start : Regime → ℝ
  | .plain => 7/15
  | _ => 3/4

def stop : Regime → ℝ
  | .plain => 3/4
  | _ => 1

def refValue : Regime → ℝ
  | .plain => 661/1000
  | .part b => b.rates.ref
  | _ => 24/25

lemma tables (j : Regime) (hr : Window j r) (hh : 0 < h) (hd : (divisor j:ℝ)*h^2 ≤ 1) :
    (∃ F G H, Barrier j (start j) (refValue j) r h F G H) ∧
    (∃ F G H, Barrier j (stop j) (refValue j) r h F G H) := by
  cases j with
  | plain => exact ⟨LowerPlain.barrier hr hh hd,UpperPlain.barrier hr hh hd⟩
  | low => exact ⟨LowerLow.barrier hr hh hd,UpperLow.barrier hr hh hd⟩
  | part b =>
    cases b
    · exact ⟨LowerSlim.barrier hr hh hd,UpperSlim.barrier hr hh hd⟩
    · exact ⟨LowerLight.barrier hr hh hd,UpperLight.barrier hr hh hd⟩
    · exact ⟨LowerMid.barrier hr hh hd,UpperMid.barrier hr hh hd⟩
    · exact ⟨LowerUpper.barrier hr hh hd,UpperUpper.barrier hr hh hd⟩
    · exact ⟨LowerHeavy.barrier hr hh hd,UpperHeavy.barrier hr hh hd⟩
    · exact ⟨LowerLarge.barrier hr hh hd,UpperLarge.barrier hr hh hd⟩
    · exact ⟨LowerLast.barrier hr hh hd,UpperLast.barrier hr hh hd⟩
  | wide => exact ⟨LowerWide.barrier hr hh hd,UpperWide.barrier hr hh hd⟩

lemma Valid.ref (hc : Valid j u c) :
    0 ≤ refValue j ∧ refValue j ≤ 1 ∧ refValue j-u ≤ 1/4 := by
  have ha := hc.applies
  have hf := hc.free
  cases j with
  | plain => norm_num [refValue]; linarith only [hf]
  | low | wide =>
    simp only [Applies] at ha
    norm_num [refValue] <;> linarith only [ha.1]
  | part b =>
    simp only [Applies] at ha
    cases b <;> norm_num [refValue,Band.rates] <;> linarith only [ha.1]

lemma Valid.combo (hc : Valid j u c) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (1-a)*start j + a*stop j = u := by
  have ha := hc.applies
  have hf := hc.free
  have ht := hc.unit
  cases j
  · change u ≤ 3/4 at ha
    refine ⟨(60*u-28)/17,by linarith only [hf],by linarith only [ha],?_⟩
    norm_num [start,stop]
    <;> ring
  all_goals
    simp only [Applies] at ha
    refine ⟨4*u-3,by linarith only [ha.1],by linarith only [ht],?_⟩
    norm_num [start,stop] <;> ring

lemma interpolate (hc : Valid j u c) (hh : 0 < h) (hd : (divisor j:ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier j u (refValue j) (tilt c) h F G H := by
  obtain ⟨⟨F,G,H,h₁⟩,P,Q,R,h₂⟩ := tables j hc.window hh hd
  obtain ⟨a,ha,ha',he⟩ := hc.combo
  have hv := blend h₁ h₂ ha ha'
  rw [he] at hv
  exact ⟨_,_,_,hv⟩

end
end Solution.Field.Stein
