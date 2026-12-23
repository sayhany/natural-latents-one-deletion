import Solution.Field.Stein.Splice

/-!
# A bound on three regions of the walk

The target includes the contribution of the quartic correction.
At the center only, a quadratic penalty pays for the difference
between the available curvature and the chosen quadratic coefficient.
-/

namespace Solution.Field.Stein
open stoch_to_det Signals Finset Real
noncomputable section

def target (j : Regime) (u r d : ℝ) :=
  2493/25000 - 44/625*u*d - 187/1000*(1-u) - charge j r

def debit (j : Regime) (u z r : ℝ) := penalty j r (7/20*u*min z 1)

def face (j : Regime) (u z r : ℝ) :=
  line j (sector j z) r (7/20*u*z)

structure Barrier (j : Regime) (u w r h : ℝ) (F G H : ℝ → ℝ) : Prop where
  oddF : Reflects F
  oddG : Reflects G
  oddH : Reflects H
  inside : ∀ y : ℝ, 10*y^2 < height j →
    target j u r (h^2) - 1/2 + gain u w (y^2) r + debit j u (y^2) r ≤ diff h F y
  middle : ∀ y : ℝ, 17 ≤ 10*y^2 → 10*y^2 < (cuts j).edge →
    target j u r (h^2) ≤ face j u (y^2) r + diff h G y
  outside : ∀ y : ℝ, target j u r (h^2) ≤ roof j r + diff h H y
  join : Ordered (height j) F G
  join' : Ordered (cuts j).edge G H

variable {j : Regime} {u w c r h : ℝ} {F G H : ℝ → ℝ}

def stitched (j : Regime) (u c : ℝ) (F G H : ℝ → ℝ) :=
  splice (Active j u c) F (splice (Below j u c) G H)

lemma center_bound (hb : Barrier j u w (tilt c) h F G H)
    (hc : Valid j u c) (hw : 0 ≤ w) (hw' : w ≤ 1) (hg : w-u ≤ 1/4)
    {y : ℝ} (ha : Active j u c y) :
    target j u (tilt c) (h^2) ≤ capLoss j u c (7/20*u*y^2) + diff h F y := by
  have hi := active_small hc ha
  have hy : y^2 ≤ 9 := by
    have hh : (height j:ℝ) ≤ 90 := by exact_mod_cast (height_limits j).2.1
    linarith only [hi,hh]
  have he := gain_bound (by linarith only [hc.bot,hc.unit] : -1 ≤ c) hc.top (sq_nonneg y) hy
    hc.free hw hw' hg (active_loss hc ha)
  change 1/2 - loss (c+7/20*u*y^2) ≤ gain u w (y^2) (tilt c) at he
  have hp : min (7/20*u*y^2) (7/20*u) = 7/20*u*min (y^2) 1 := by
    rw [mul_min_of_nonneg _ _ (by linarith only [hc.nonneg] : 0 ≤ 7/20*u),mul_one]
  unfold Active at ha
  rw [capLoss,if_pos ha,hp]
  have hv := hb.inside y hi
  unfold debit at hv
  linarith only [he,hv]

lemma outside_bound (hb : Barrier j u w (tilt c) h F G H)
    (hc : Valid j u c) (hh : 0 < h) (hh' : h^2 ≤ 1/7)
    {y : ℝ} (hy : 0 ≤ y) (hs : h*y ≤ 1) (ha : ¬ Active j u c y) :
    target j u (tilt c) (h^2) ≤ capLoss j u c (7/20*u*y^2) +
      diff h (splice (Below j u c) G H) y := by
  have hu := hc.nonneg
  have he : ¬ 7/20*u*y^2 ≤ 3/5 := fun hz =>
    ha (hc.minor (by positivity) (by linarith only [hc.top,hz]))
  unfold Active at ha
  rw [capLoss,if_neg ha,ceiling]
  have hp := below_central hc
  by_cases hn : Below j u c y
  · rw [min_eq_right (hn.resolve_left he).le]
    have hy' : 17 ≤ 10*y^2 := by
      linarith only [not_le.mp he,mul_le_mul_of_nonneg_right hc.unit (sq_nonneg y)]
    exact (hb.middle y hy' (hp.width hn)).trans (add_le_add (line_le j _ _ _)
      (join_active hp hb.join' hh hh' hy hs hn))
  rw [min_eq_left (not_lt.mp (not_or.mp hn).2)]
  exact (hb.outside y).trans (add_le_add_right (join_inactive hp hb.join' hh hh' hy hn) _)

theorem splice_bound (hb : Barrier j u w (tilt c) h F G H)
    (hc : Valid j u c) (hw : 0 ≤ w) (hw' : w ≤ 1) (hg : w-u ≤ 1/4)
    (hh : 0 < h) (hh' : h^2 ≤ 1/7) {y : ℝ} (hs : |h*y| ≤ 1) :
    target j u (tilt c) (h^2) ≤ capLoss j u c (7/20*u*y^2) +
      diff h (stitched j u c F G H) y := by
  have hp := active_central hc
  have hj := ordered_splice hb.join hb.join' (height_limits j).2.2 (Below j u c)
  have ho := splice_neg hp hb.oddF (splice_neg (below_central hc) hb.oddG hb.oddH)
  rw [stitched,← diff_abs ho,← sq_abs y]
  have hy := abs_nonneg y
  rw [abs_mul,abs_of_pos hh] at hs
  by_cases ha : Active j u c |y|
  · exact (center_bound hb hc hw hw' hg ha).trans
      (add_le_add_right (join_active hp hj hh hh' hy hs ha) _)
  exact (outside_bound hb hc hh hh' hy hs ha).trans
      (add_le_add_right (join_inactive hp hj hh hh' hy ha) _)

end
end Solution.Field.Stein
