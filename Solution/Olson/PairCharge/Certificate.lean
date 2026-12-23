-- Adapted from AlexisOlson/natural-latents, commit f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c.
-- Copyright 2026 Alexis Olson. Apache-2.0. See LICENSE and NOTICE in this directory.
-- Modified for the pinned stoch_to_det and Mathlib, including imports and namespaces.
-- New rational price, correction slope, and positivity certificates for the pair estimate.
-- Original work by Alexis Olson, Apache-2.0 (see NOTICE), October 2026, written for this repository
-- (namespace Solution.Olson); not part of the earlier repository
-- github.com/AlexisOlson/stochastic-to-deterministic-latents.
-- This file builds on and cites the definitions of DLorell/stoch_to_det (Apache-2.0).
import Solution.Olson.Definitions

/-!
# Scalar certificates for the strengthened pair charge

A cubic lower bound on the separation price and a modified correction slope
give three quintics. For each one, expand the remainder in products of s
and 1 - s after removing a positive constant and a nonnegative square term.

## Attribution

Original work by Alexis Olson, October 2026, written for this repository; not part of the
earlier repository github.com/AlexisOlson/stochastic-to-deterministic-latents.
This file builds on and cites the definitions of
[`DLorell/stoch_to_det`](https://github.com/DLorell/stoch_to_det), Apache-2.0.
-/

namespace Solution.Olson

noncomputable section

abbrev chargeCubic (s : ℝ) := 253*s/2500 + 19*s^2/1000 + 9*s^3/1000

abbrev pairChargeProfile (s : ℝ) : ℝ := 187/1600 - chargeCubic s

abbrev pairChargeSlope (s : ℝ) : ℝ := (17 - 33 * s) / 25

abbrev pairChargeWeight (s : ℝ) : ℝ := 13 * pairChargeSlope s + 2 * s

/-- The residual denominator `B(s, j)` (paper §4.4, display (B)); not the latent budget `B`. -/
abbrev pairChargeDenominator (s j : ℝ) : ℝ :=
  15 + 32 * j - (178/25 + 74 * j / 5) * s + (21/25 + 46 * j / 25 - j^2) * s^2
    - 32 * pairChargeSlope s * (j * (1 - s / 4) - 1/4)
    + 2/15 * (pairChargeWeight s)^2 * (1/2 - j)

/-- The scalar quantity of the certificate, `F(s, j) = 3 (1 - s + s j)^2 - G(s) B(s, j)`. -/
abbrev pairChargeScalar (s j : ℝ) : ℝ :=
  3 * (1 - s + s * j)^2 - pairChargeProfile s * pairChargeDenominator s j

/-- Numerator of the derivative of the price minus the cubic. -/
abbrev residualPrice (x : ℝ) :=
  (x - 17/40)^2 * (9 + 456*x + 75*x*(2-x))/50000 +
    (1399 + 1106*x + 1935*x^2 + 900*x^3 + 18750*x^4)/80000000

lemma pairCharge_price {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    chargeCubic t ≤ (9/100 : ℝ) * separationPrice t := by
  let F : ℝ → ℝ := fun x => 9/100 * (-2 * Real.log (affinityPoly x)) - chargeCubic x
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 2) :
      HasDerivAt F (residualPrice x / affinityPoly x) x := by
    have hb : affinityPoly x ≠ 0 := (affinityPoly_pos x hx.2).ne'
    have hbd : HasDerivAt affinityPoly (-9/16 + 3*x/32) x := by
      have hid : affinityPoly = (fun y : ℝ => 1 - (9/16)*y + (3/64)*y^2) := by
        funext y
        unfold affinityPoly
        ring
      rw [hid]
      apply (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul (9/16))).add
        (((hasDerivAt_id x).pow 2).const_mul (3/64))).congr_deriv
      norm_num
      ring
    have hp := (((hbd.log hb).const_mul (-2)).const_mul (9/100)).sub
      ((((hasDerivAt_id x).const_mul (253/2500)).add
        (((hasDerivAt_id x).pow 2).const_mul (19/1000))).add
        (((hasDerivAt_id x).pow 3).const_mul (9/1000)))
    have hid : F = ((fun y : ℝ => (9/100) * (-2*Real.log (affinityPoly y))) -
      (((fun y : ℝ => (253/2500)*id y) + (fun y : ℝ => (19/1000)*(id^2) y)) +
        (fun y : ℝ => (9/1000)*(id^3) y))) := by
      funext y
      dsimp [F,chargeCubic]
      ring
    rw [hid]
    apply hp.congr_deriv
    norm_num only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hb]
    unfold affinityPoly
    ring
  have hm : MonotoneOn F (Set.Icc (0:ℝ) 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (0:ℝ) 2 := interior_subset hx
      rw [(hd x hx').deriv]
      have h₁ := hx'.1
      have h₂ : 0 ≤ 2 - x := sub_nonneg.mpr hx'.2
      exact div_nonneg (by unfold residualPrice; positivity) (affinityPoly_pos x hx'.2).le
  have h := hm (by simp) ⟨ht, ht2⟩ ht
  have hzero : F 0 = 0 := by simp [F, chargeCubic, affinityPoly]
  rw [hzero] at h
  exact sub_nonneg.mp h

lemma quintic_low {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < pairChargeScalar s (1/16) := by
  have h : pairChargeScalar s (1/16) =
      1/10000 + (s-73/100)^2*(114*s*(1-s)^2 + 250*s^2*(1-s) + 145*s^3)/100 +
      (326504800*(1-s)^5 + 3132388032*s*(1-s)^4 + 297459357*s^2*(1-s)^3 +
        362233831*s^3*(1-s)^2 + 199265039*s^4*(1-s) + 523322573*s^5)/96000000000 := by
    unfold pairChargeScalar pairChargeProfile chargeCubic pairChargeDenominator
      pairChargeWeight pairChargeSlope
    ring
  rw [h]
  have : 0 ≤ 1-s := sub_nonneg.mpr hs1
  positivity

lemma quintic_high {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < pairChargeScalar s (1/2) := by
  have h : pairChargeScalar s (1/2) =
      1/20000 + (s-9/100)^2*(143*(1-s)^3 + 357*s*(1-s)^2)/100 +
      (4168*(1-s)^5 + 156*s*(1-s)^4 + 15967*s^2*(1-s)^3 +
        147133*s^3*(1-s)^2 + 12835789*s^4*(1-s) + 4012915*s^5)/4000000 := by
    unfold pairChargeScalar pairChargeProfile chargeCubic pairChargeDenominator
      pairChargeWeight pairChargeSlope
    ring
  rw [h]
  have : 0 ≤ 1-s := sub_nonneg.mpr hs1
  positivity

lemma quintic_middle {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < (pairChargeScalar s (1/16) + pairChargeScalar s (1/2)) / 2 -
      49/512 * (3 + pairChargeProfile s) * s^2 := by
  have h : (pairChargeScalar s (1/16) + pairChargeScalar s (1/2)) / 2 -
      49/512 * (3 + pairChargeProfile s) * s^2 =
      1/10000 + (95856550*(1-s)^5 + 2607642252*s*(1-s)^4 + 5353679577*s^2*(1-s)^3 +
        6577720591*s^3*(1-s)^2 + 6444253229*s^4*(1-s) + 3254852153*s^5)/12000000000 := by
    unfold pairChargeScalar pairChargeProfile chargeCubic pairChargeDenominator
      pairChargeWeight pairChargeSlope
    ring
  rw [h]
  have : 0 ≤ 1-s := sub_nonneg.mpr hs1
  positivity

/-- C9, (INTERPOLATION) and (SCALAR): `G(s) B(s, j) < 3 (1 - s + s j)^2` on `[0,1] × [1/16, 1/2]`.
With `q = (16 j - 1)/7`, `F(s, j) = (1-q)^2 F_l + 2 q (1-q) F_m + q^2 F_h` exactly. -/
lemma pairCharge_scalar_certificate {s j : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hjlo : 1/16 ≤ j) (hjhi : j ≤ 1/2) :
    pairChargeProfile s * pairChargeDenominator s j < 3 * (1 - s + s * j)^2 := by
  let q : ℝ := (16*j - 1)/7
  let m : ℝ := (pairChargeScalar s (1/16) + pairChargeScalar s (1/2))/2 -
    49/512 * (3 + pairChargeProfile s) * s^2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hlo := quintic_low hs hs1
  have hhi := quintic_high hs hs1
  have hmid : 0 < m := quintic_middle hs hs1
  have hid : pairChargeScalar s j =
      (1 - q)^2 * pairChargeScalar s (1/16) + 2*q*(1-q)*m +
        q^2 * pairChargeScalar s (1/2) := by
    dsimp [q, m, pairChargeScalar, pairChargeProfile, pairChargeDenominator,
      pairChargeSlope, pairChargeWeight, chargeCubic]
    ring
  have hmidterm : 0 ≤ 2*q*(1-q)*m :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq0) (sub_nonneg.mpr hq1)) hmid.le
  have hf : 0 < pairChargeScalar s j := by
    rw [hid]
    by_cases hhalf : q ≤ 1/2
    · have hleft : 0 < 1 - q := by linarith
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hleft) hlo) hmidterm)
        (mul_nonneg (sq_nonneg q) hhi.le)
    · have hright : 0 < q := by linarith
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg (sq_nonneg (1-q)) hlo.le) hmidterm)
        (mul_pos (sq_pos_of_pos hright) hhi)
  dsimp [pairChargeScalar] at hf
  linarith

/-- C6, the asymmetry bracket of (R4): at least `70` (hence nonnegative) on `0 ≤ s ≤ 1`, `j ≤ 1/2`,
for every `w = z^2 ≥ 0`. -/
lemma pairCharge_asymmetry_bracket {s j w : ℝ} (_hs : 0 ≤ s) (hs1 : s ≤ 1) (hj : j ≤ 1/2)
    (hw : 0 ≤ w) :
    70 ≤ 48 * (3 - 101 * s / 120 + (7/200 - j / 24) * s^2 + s^2 * w / 16)
      + 32 * pairChargeSlope s * (3/2 - s / 2) + (pairChargeWeight s)^2 / 5 := by
  have h₀ : 0 ≤ 7/200 - j/24 := by linarith
  have h₁ : -(16/25) ≤ pairChargeSlope s := by unfold pairChargeSlope; linarith
  have h₂ : 0 ≤ 3/2 - s/2 := by linarith
  linarith only [hs1,mul_nonneg h₀ (sq_nonneg s),mul_nonneg (sq_nonneg s) hw,
    mul_le_mul_of_nonneg_right h₁ h₂,sq_nonneg (pairChargeWeight s)]

/-- C5-C6, (R3)/(R4) as one exact identity. `D` is the integrated variance of the statistic in the form of
`pairCharge_fixed_coefficient_data` at `c = 1/5`; `Xc` is the averaged correction product (X);
`rho`, `h` are the averaged defect norm and cross moment; `v = a b / s^2`, so `z^2 = 1 - 4 v`. -/
lemma pairCharge_residual_identity (s j v rho h D Xc : ℝ) (hs : s ≠ 0)
    (hD : D = (9 * v - 2) / 3 + j / 6 - s^2 * v^2 / 4 - s * v * ((1 + s * j) / 4) / 6
      - ((1 + s * j) / 4)^2 / 12
      + 2 * (1/5) * s * (3/8 - 2 * v - j / 6 + s * (v / 3 + j / 24))
      + (1/5)^2 * s * (7/12 - s / 2 + 2 * s * v / 3 + s * j / 12))
    (hX : Xc = j * (1 - s / 4) - 1/4 + (3/2 - s / 2) * (1 - 4 * v) - rho / (10 * s)) :
    192 * (D - pairChargeSlope s / 6 * Xc
        + (pairChargeSlope s)^2 * (5 * rho + 6 * h) / (60 * s^2)) =
      pairChargeDenominator s j
      - (1 - 4 * v) * (48 * (3 - 101 * s / 120 + (7/200 - j / 24) * s^2 + s^2 * (1 - 4 * v) / 16)
          + 32 * pairChargeSlope s * (3/2 - s / 2) + (pairChargeWeight s)^2 / 5)
      - 2 / (15 * s^2) * (36 * (pairChargeSlope s)^2 * (rho - 4 * h)
          - 12 * pairChargeSlope s * pairChargeWeight s * rho
          + (pairChargeWeight s)^2 * (s^2 * (6 * v - 1 - j))) := by
  subst D Xc
  unfold pairChargeDenominator pairChargeWeight pairChargeSlope
  field_simp [hs]
  ring

/-- C6, the direct residual bound `192 Res ≤ B(s, j)` in scalar form. -/
lemma pairCharge_residual_le_denominator (s j v rho h D Xc : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hj : j ≤ 1/2) (hv : v ≤ 1/4)
    (hD : D = (9 * v - 2) / 3 + j / 6 - s^2 * v^2 / 4 - s * v * ((1 + s * j) / 4) / 6
      - ((1 + s * j) / 4)^2 / 12
      + 2 * (1/5) * s * (3/8 - 2 * v - j / 6 + s * (v / 3 + j / 24))
      + (1/5)^2 * s * (7/12 - s / 2 + 2 * s * v / 3 + s * j / 12))
    (hX : Xc = j * (1 - s / 4) - 1/4 + (3/2 - s / 2) * (1 - 4 * v) - rho / (10 * s))
    (hQ : 0 ≤ 36 * (pairChargeSlope s)^2 * (rho - 4 * h)
          - 12 * pairChargeSlope s * pairChargeWeight s * rho
          + (pairChargeWeight s)^2 * (s^2 * (6 * v - 1 - j))) :
    192 * (D - pairChargeSlope s / 6 * Xc
        + (pairChargeSlope s)^2 * (5 * rho + 6 * h) / (60 * s^2)) ≤
      pairChargeDenominator s j := by
  have hid := pairCharge_residual_identity s j v rho h D Xc hs.ne' hD hX
  have hz : 0 ≤ 1 - 4*v := by linarith
  have hb := pairCharge_asymmetry_bracket hs.le hs1 hj hz
  have hterm : 0 ≤ (1 - 4*v) *
      (48 * (3 - 101*s/120 + (7/200 - j/24)*s^2 + s^2*(1 - 4*v)/16) +
        32*pairChargeSlope s*(3/2 - s/2) + (pairChargeWeight s)^2/5) :=
    mul_nonneg hz (by linarith)
  have hfactor : 0 ≤ 2 / (15*s^2) := by positivity
  have hlast := mul_nonneg hfactor hQ
  linarith only [hid, hterm, hlast]

end

end Solution.Olson
