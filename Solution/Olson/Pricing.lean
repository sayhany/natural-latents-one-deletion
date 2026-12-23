-- Adapted from AlexisOlson/natural-latents, commit f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c.
-- Copyright 2026 Alexis Olson. Apache-2.0. See LICENSE and NOTICE in this directory.
-- Modified for the pinned stoch_to_det and Mathlib, including imports and namespaces.
-- Use the new pair charge and reference exponent. Expose the common mismatch payment for use in Solution.Coarse.
-- Original work by Alexis Olson, Apache-2.0 (see NOTICE), October 2026, first written on an unpublished branch of
-- github.com/AlexisOlson/stochastic-to-deterministic-latents; reorganised for this repository
-- (namespace Solution.Olson, declarations renamed, unused material removed).
-- This file builds on and cites the definitions of DLorell/stoch_to_det (Apache-2.0).
import Solution.Olson.Setup
import Solution.Olson.Ledger
import Solution.Olson.ExponentialRace
import Solution.Olson.Cap
import Solution.Olson.Affinity
import Solution.Olson.Payment
import Solution.Olson.PairCharge

/-!
# The bound for connected laws

Assembling the results of the earlier modules at the exponent `a = 2341/500`, with
`beta = 9 / 100` and `gamma = 187/1600`, gives in nats

    TNat p ≤ (349/50) * tauNat p.

The theorem `T_le_of_connected` combines `exists_setup_of_connected`, the exponential race,
the cap on its Gamma-form price, the pair charge, the mismatch payment, and the ledger inequality.

The cap at `2341/500` lies below `u = 987/5000`. Both coefficients
`1 + 3u(1 + 2β)/γ` and `(3a - 1)/2 + 3uβ/γ` are at most `349/50`.

## Attribution

Original work by Alexis Olson, October 2026, first written on an unpublished branch of
github.com/AlexisOlson/stochastic-to-deterministic-latents.
This file builds on and cites the definitions of
[`DLorell/stoch_to_det`](https://github.com/DLorell/stoch_to_det), Apache-2.0.

The method is powered-reference race coding with a coordinate ledger, from
[pull request #6](https://github.com/DLorell/stoch_to_det/pull/6) by Jeremy Gillen.
-/

namespace Solution.Olson

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Payment for the mismatch of a connected optimal setup. -/
theorem setup_charge {p : Law X Y} (hp : stoch_to_det.IsPMF p) (D : CommonSetup p) :
    187/1600 * mismatch D.L ≤ (1+2*(9/100))*mediation D.L + (9/100)*redundancy D.L := by
  have haffinity : ∀ i j : D.L.ι, i ≠ j → AffinityBound (D.L.comp i) (D.L.comp j) := by
    intro i j hij
    have hpair : CommonSupportPair (stoch_to_det.support p) D.w
        (D.L.comp i) (D.L.comp j) :=
      ⟨D.feasible, D.contact i, D.contact j, D.positive i, D.positive j,
        fun heq => hij (D.distinct heq)⟩
    exact affinity_bound hpair (contact_moments hpair)
  exact mismatch_payment hp D (9/100) (187/1600) (by norm_num) (by norm_num)
    haffinity (replica_budget hp D.L) pairCharge_C

/-- Keep the calibrated label and its price at any admissible exponent. -/
theorem exists_priced_seed {p : Law X Y} (hp : stoch_to_det.IsPMF p)
    (hconn : stoch_to_det.IsConnected (stoch_to_det.support p))
    (a u : ℝ) (ha : 1 < a) (hu : 0 ≤ u) (hb : gammaPriceCap a ≤ u) :
    ∃ (L : stoch_to_det.Latent p) (F : CalibratedSeededFamily L),
      mediation L + redundancy L = tauNat p ∧
      0 ≤ mediation L ∧ 0 ≤ redundancy L ∧
      187/1600 * seedEntropy F ≤ (187/1600*a+2*u*(9/100))*redundancy L +
        2*u*(1+2*(9/100))*mediation L := by
  obtain ⟨D⟩ := exists_setup_of_connected hp hconn
  obtain ⟨F, hF⟩ := exists_race hp D.L D.rows_pos a ha
  have hj : gammaPrice a ≤ u := (racePrice_lt_capC3b a ha).le.trans hb
  have hd : 0 ≤ mismatch D.L :=
    stoch_to_det.SharedRace.categoricalMismatch_nonneg_of_support hp
      (fun z hz => race_posterior_isPMF hp D.L z hz)
  have hjd := mul_le_mul_of_nonneg_right hj hd
  have hh : seedEntropy F ≤ a * redundancy D.L + 2 * u * mismatch D.L := by
    linarith only [hF, hjd]
  have hcharge := setup_charge hp D
  have hM : 0 ≤ mediation D.L :=
    nats_nonneg_iff.mpr
      (stoch_to_det.condMI_nonneg D.L.joint_isPMF
        (fun w => w.2.1) (fun w => w.2.2) (fun w => w.1))
  have hB : 0 ≤ redundancy D.L :=
    nats_nonneg_iff.mpr
      (add_nonneg
        (stoch_to_det.condMI_nonneg D.L.joint_isPMF
          (fun w => w.1) (fun w => w.2.1) (fun w => w.2.2))
        (stoch_to_det.condMI_nonneg D.L.joint_isPMF
          (fun w => w.1) (fun w => w.2.2) (fun w => w.2.1)))
  refine ⟨D.L,F,D.attained,hM,hB,?_⟩
  linarith only [hh,mul_le_mul_of_nonneg_left hcharge hu]

/-- `TNat p ≤ (349/50) * tauNat p`, in nats, for a law with connected support. -/
theorem T_le_of_connected {p : Law X Y} (hp : stoch_to_det.IsPMF p)
    (hconn : stoch_to_det.IsConnected (stoch_to_det.support p)) :
    TNat p ≤ (349/50 : ℝ)*tauNat p := by
  obtain ⟨L,F,ht,hM,hB,h⟩ := exists_priced_seed hp hconn (2341/500) (987/5000)
    (by norm_num) (by norm_num) (by norm_num [gammaPriceCap])
  rw [← ht]
  linarith only [T_le_ledger hp L F,h,hM,hB]

end

end Solution.Olson
