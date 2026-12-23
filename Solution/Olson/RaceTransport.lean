-- Adapted from AlexisOlson/natural-latents, commit f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c.
-- Copyright 2026 Alexis Olson. Apache-2.0. See LICENSE and NOTICE in this directory.
-- Modified for the pinned stoch_to_det and Mathlib, including imports and namespaces.
-- The transport here allows two exponents for a single calibrated family.
-- Original work by Alexis Olson, Apache-2.0 (see NOTICE), October 2026, first written on an unpublished branch of
-- github.com/AlexisOlson/stochastic-to-deterministic-latents; reorganised for this repository
-- (namespace Solution.Olson, declarations renamed, unused material removed).
-- This file builds on and cites the definitions of DLorell/stoch_to_det (Apache-2.0).
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw
import Solution.Olson.Definitions

/-!
# Transport lemmas for the exponential race

Finite-map and arbitrary-latent transport for the race of the next two modules: the posterior
rows as probability laws, the calibration of the seed law, the transport of conditional mutual
information along the winner map, the Gibbs inequality against a reference law, and the reduction
(`race_of_single_law`) of the arbitrary-latent statement to a statement about one law with one
rate vector.

The statements are in nats.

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

/- Finite-map and arbitrary-latent transport for the race. -/
omit [DecidableEq X] [DecidableEq Y] in
lemma race_posterior_isPMF {p : Law X Y} (hp : stoch_to_det.IsPMF p)
    (L : stoch_to_det.Latent p) (z : X × Y) (hz : p z ≠ 0) :
    stoch_to_det.IsPMF (fun i => posterior L i z) := by
  constructor
  · intro i
    exact div_nonneg
      (mul_nonneg (L.prior_isPMF.nonneg i) ((L.comp_isPMF i).nonneg z)) (hp.nonneg z)
  · unfold stoch_to_det.mass posterior
    rw [← Finset.sum_div, L.mixture z, div_self hz]

lemma race_clock_probability {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (r : κ → ℝ) (hr : stoch_to_det.IsPMF r) (hpos : ∀ i, 0 < r i) (i : κ) :
    (∫ E : κ → ℝ, (if stoch_to_det.SharedRace.clockArgmin r E = i then (1 : ℝ) else 0)
      ∂stoch_to_det.clockLaw κ) = r i := by
  let : MeasurableSpace κ := ⊤
  have hm := Solution.Olson.measurable_clockArgmin r
  have hint : Integrable
      (fun E : κ → ℝ => if stoch_to_det.SharedRace.clockArgmin r E = i then (1 : ℝ) else 0)
      (stoch_to_det.clockLaw κ) := by
    apply Integrable.of_bound
      (Measurable.ite ((measurableSet_singleton i).preimage hm)
        measurable_const measurable_const).aestronglyMeasurable 1
    filter_upwards [] with E
    split <;> norm_num
  rw [Solution.Olson.integral_clock_eq_sum_strictClockWin r hpos
    (by simpa [stoch_to_det.mass] using hr.total) _ hint]
  have hcell (b : κ) :
      (∫ E : κ → ℝ, (if stoch_to_det.SharedRace.clockArgmin r E = i then (1 : ℝ) else 0)
        ∂(stoch_to_det.clockLaw κ).restrict {E | stoch_to_det.strictClockWin r b E}) =
      if b = i then r b else 0 := by
    calc
      _ = ∫ _E : κ → ℝ, (if b = i then (1 : ℝ) else 0)
          ∂(stoch_to_det.clockLaw κ).restrict {E | stoch_to_det.strictClockWin r b E} := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (Solution.Olson.strictClockWin_measurableSet r b)] with E hE
        rw [Solution.Olson.clockArgmin_eq_of_strictClockWin r E b hE]
      _ = _ := by
        by_cases hbi : b = i
        · simp only [hbi, ite_true, integral_const, smul_eq_mul, mul_one, measureReal_def,
            Measure.restrict_apply_univ]
          rw [stoch_to_det.clockLaw,
            stoch_to_det.pi_exp_strictClockWin r hpos
              (by simpa [stoch_to_det.mass] using hr.total)]
          exact ENNReal.toReal_ofReal (hr.nonneg i)
        · simp [hbi]
  simp_rw [hcell]
  simp

lemma race_seed_probability {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (r : κ → ℝ) (hr : stoch_to_det.IsPMF r) (hpos : ∀ i, 0 < r i) (i : κ) :
    (∫ G : κ → ℝ, (if stoch_to_det.SharedRace.weightedLexWinner r G = i then (1 : ℝ) else 0)
      ∂stoch_to_det.seedLaw κ) = r i := by
  let : MeasurableSpace κ := ⊤
  have hm : Measurable (stoch_to_det.SharedRace.weightedLexWinner r) := by
    unfold stoch_to_det.SharedRace.weightedLexWinner
    apply stoch_to_det.measurable_lexMax
    intro b
    exact measurable_const.add (measurable_pi_apply b)
  have hg : Measurable (fun E : κ → ℝ => fun b => -Real.log (E b)) :=
    measurable_pi_lambda _ fun b => (Real.measurable_log.comp (measurable_pi_apply b)).neg
  unfold stoch_to_det.seedLaw
  have hf : AEStronglyMeasurable
      (fun G : κ → ℝ => if stoch_to_det.SharedRace.weightedLexWinner r G = i then (1 : ℝ) else 0)
      ((stoch_to_det.clockLaw κ).map (fun E b => -Real.log (E b))) := by
    have hmset : MeasurableSet {G : κ → ℝ | stoch_to_det.SharedRace.weightedLexWinner r G = i} := by
      exact (measurableSet_singleton i).preimage hm
    exact (Measurable.ite hmset measurable_const measurable_const).aestronglyMeasurable
  rw [integral_map hg.aemeasurable hf]
  calc
    _ = ∫ E : κ → ℝ, (if stoch_to_det.SharedRace.clockArgmin r E = i then (1 : ℝ) else 0)
        ∂stoch_to_det.clockLaw κ := by
      apply integral_congr_ae
      filter_upwards [stoch_to_det.SharedRace.ae_clockLaw_pos (κ := κ)] with E hE
      have heq : stoch_to_det.SharedRace.weightedLexWinner r (fun b => -Real.log (E b)) =
          stoch_to_det.SharedRace.clockArgmin r E :=
        stoch_to_det.SharedRace.weightedLexWinner_clock_eq_argmin r E hpos hE
      rw [heq]
    _ = r i := race_clock_probability r hr hpos i

lemma race_finite_expectation {Ω κ : Type} [Fintype Ω] [Fintype κ]
    [DecidableEq Ω] [DecidableEq κ] [Nonempty κ]
    (r : Ω → κ → ℝ) (f : (Ω → κ) → ℝ) :
    (∑ A : Ω → κ,
      (∫ G : κ → ℝ, (if stoch_to_det.SharedRace.sharedWinner r G = A then (1 : ℝ) else 0)
        ∂stoch_to_det.seedLaw κ) * f A) =
      ∫ G : κ → ℝ, f (stoch_to_det.SharedRace.sharedWinner r G) ∂stoch_to_det.seedLaw κ := by
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [] with G
    simp
  · intro A _
    exact Solution.Olson.integrable_sharedWinner_code r
      (fun B => (if B = A then (1 : ℝ) else 0) * f A)

lemma race_map_calibrated {p : Law X Y} (hp : stoch_to_det.IsPMF p)
    (L : stoch_to_det.Latent p)
    (hrows : ∀ z ∈ stoch_to_det.support p, ∀ i, 0 < posterior L i z) :
    ∃ F : CalibratedSeededFamily L,
      F.seedLaw = fun A => ∫ G : L.ι → ℝ,
        (if stoch_to_det.SharedRace.sharedWinner (fun z i => posterior L i z) G = A then (1 : ℝ) else 0)
        ∂stoch_to_det.seedLaw L.ι := by
  let r : X × Y → L.ι → ℝ := fun z i => posterior L i z
  let w : (X × Y → L.ι) → ℝ := fun A => ∫ G : L.ι → ℝ,
    (if stoch_to_det.SharedRace.sharedWinner r G = A then (1 : ℝ) else 0)
      ∂stoch_to_det.seedLaw L.ι
  have hw : stoch_to_det.IsPMF w := by
    constructor
    · intro A
      apply integral_nonneg
      intro G
      change 0 ≤ if stoch_to_det.SharedRace.sharedWinner r G = A then (1 : ℝ) else 0
      split <;> norm_num
    · change ∑ A, w A = 1
      have he := race_finite_expectation r (fun _ => (1 : ℝ))
      simpa [w] using he
  have hc (z : X × Y) (hz : z ∈ stoch_to_det.support p) (i : L.ι) :
      (∑ A, if A z = i then w A else 0) = posterior L i z := by
    have he := race_finite_expectation r (fun A => if A z = i then (1 : ℝ) else 0)
    change (∑ A, w A * (if A z = i then (1 : ℝ) else 0)) = _ at he
    simp only [mul_ite, mul_one, mul_zero] at he
    rw [he]
    exact race_seed_probability (r z)
      (race_posterior_isPMF hp L z (by simpa [stoch_to_det.support] using hz)) (hrows z hz) i
  exact ⟨⟨w,hw,hc⟩,rfl⟩

lemma race_condMI_transport {p : Law X Y} (L : stoch_to_det.Latent p)
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] (g : X × Y → Γ) :
    stoch_to_det.condMI Prod.fst Prod.snd (fun zi : (X × Y) × L.ι => g zi.1)
        (stoch_to_det.SharedRace.posteriorJoint p (fun z i => posterior L i z)) =
      stoch_to_det.condMI Prod.fst Prod.snd (fun lz : L.ι × (X × Y) => g lz.2) L.joint := by
  have hposterior :
      stoch_to_det.SharedRace.posteriorJoint p (fun z i => posterior L i z) =
        stoch_to_det.push Prod.swap L.joint := by
    funext ⟨⟨x,y⟩,i⟩
    rw [stoch_to_det.SharedRace.posteriorJoint, mul_posterior_eq_joint L i (x,y)]
    unfold stoch_to_det.push
    symm
    apply Finset.sum_eq_single (i,(x,y))
    · intro b hb hne
      exact (hne (Prod.swap_injective (Finset.mem_filter.mp hb).2)).elim
    · simp
  rw [hposterior, stoch_to_det.FiniteInfo.condMI_push_source]
  exact stoch_to_det.FiniteInfo.condMI_comm L.joint_isPMF Prod.snd Prod.fst (fun lz => g lz.2)

private lemma condMI_pair_coordinate
    {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    {m : A → ℝ} (hm : stoch_to_det.IsPMF m) (k : A → D) (f : A → B) (g : A → C)
    (pair : B → C → E) (getG : E → C) (hpair : ∀ b c, getG (pair b c) = c) :
    stoch_to_det.condMI k (fun a => pair (f a) (g a)) f m =
      stoch_to_det.condMI k g f m := by
  have hpairH := stoch_to_det.Hvar_eq_of_leftInverse hm (fun a => (g a, f a))
    (fun gf => (pair gf.2 gf.1, gf.2)) (fun ef => (getG ef.1, ef.2))
    (fun gf => by simp [hpair])
  have hprefixedH := stoch_to_det.Hvar_eq_of_leftInverse hm (fun a => (k a, g a, f a))
    (fun kgf => (kgf.1, pair kgf.2.2 kgf.2.1, kgf.2.2))
    (fun kef => (kef.1, getG kef.2.1, kef.2.2)) (fun kgf => by simp [hpair])
  dsimp only [Function.comp_def] at hpairH hprefixedH
  unfold stoch_to_det.condMI
  rw [hpairH, hprefixedH]

/-- Each conditional entropy of the same calibrated map can be estimated
with its own reference exponent. The winner law is independent of both choices. -/
lemma race_of_single_law {p : Law X Y} (hp : stoch_to_det.IsPMF p)
    (L : stoch_to_det.Latent p)
    (hrows : ∀ z ∈ stoch_to_det.support p, ∀ i, 0 < posterior L i z)
    (a b : ℝ) (ha : 1 < a) (hb : 1 < b)
    (hsingle : ∀ c : ℝ, 1 < c → ∀ (μ : X × Y → ℝ) (r : X × Y → L.ι → ℝ),
      stoch_to_det.IsPMF μ → (∀ z, μ z ≠ 0 → stoch_to_det.IsPMF (r z)) →
      (∀ z, μ z ≠ 0 → ∀ i, 0 < r z i) →
      sharedRaceEntropyNat μ r ≤
        c * MINat Prod.fst Prod.snd (stoch_to_det.SharedRace.posteriorJoint μ r) +
        gammaPrice c * stoch_to_det.SharedRace.categoricalMismatch μ r) :
    ∃ F : CalibratedSeededFamily L, seedEntropy F ≤
      a * condMINat Prod.fst (fun w => w.2.1) (fun w => w.2.2) L.joint +
      b * condMINat Prod.fst (fun w => w.2.2) (fun w => w.2.1) L.joint +
      (gammaPrice a + gammaPrice b) * mismatch L := by
  obtain ⟨F,hw⟩ := race_map_calibrated hp L hrows
  refine ⟨F, ?_⟩
  let r : X × Y → L.ι → ℝ := fun z i => posterior L i z
  have hr (z : X × Y) (hz : p z ≠ 0) : stoch_to_det.IsPMF (r z) :=
    race_posterior_isPMF hp L z hz
  have hrpos (z : X × Y) (hz : p z ≠ 0) (i : L.ι) : 0 < r z i :=
    hrows z (by simpa [stoch_to_det.support] using hz) i
  let bits := fun c => gammaPrice c / nats 1
  have hc (c : ℝ) : nats (bits c) = gammaPrice c := by
    dsimp [bits, nats]
    field_simp [(Real.log_pos one_lt_two).ne']
  have hsingleBits (c : ℝ) (hc' : 1 < c) :
      SharedRaceEntropyBound (Ω := X × Y) (κ := L.ι) c (bits c) := by
    intro μ r hμ hr hrpos
    apply nats_le_nats_iff.mp
    have hn := hsingle c hc' μ r hμ hr hrpos
    have hbd : nats (bits c * stoch_to_det.SharedRace.categoricalMismatch μ r) =
        gammaPrice c * stoch_to_det.SharedRace.categoricalMismatch μ r := by
      rw [mul_comm (bits c) _, nats_mul_left, hc, mul_comm]
    simpa only [sharedRaceEntropyNat_eq, MINat_eq, nats_add, nats_mul_left c, hbd] using hn
  have hX := conditional_entropy_le_of_uniform_entropy_bound
    b (bits b) (hsingleBits b hb) hp hr hrpos Prod.fst
  have hY := conditional_entropy_le_of_uniform_entropy_bound
    a (bits a) (hsingleBits a ha) hp hr hrpos Prod.snd
  change _ ≤ b * stoch_to_det.condMI Prod.fst Prod.snd
    (fun zi : (X × Y) × L.ι => zi.1.1)
      (stoch_to_det.SharedRace.posteriorJoint p (fun z i => posterior L i z)) + bits b * mismatch L at hX
  change _ ≤ a * stoch_to_det.condMI Prod.fst Prod.snd
    (fun zi : (X × Y) × L.ι => zi.1.2)
      (stoch_to_det.SharedRace.posteriorJoint p (fun z i => posterior L i z)) + bits a * mismatch L at hY
  rw [race_condMI_transport L Prod.fst,
    condMI_pair_coordinate L.joint_isPMF Prod.fst (fun lz => lz.2.1)
      (fun lz => lz.2.2) (fun x y => (x, y)) Prod.snd (fun _ _ => rfl)] at hX
  rw [race_condMI_transport L Prod.snd,
    condMI_pair_coordinate L.joint_isPMF Prod.fst (fun lz => lz.2.2)
      (fun lz => lz.2.1) (fun y x => (x, y)) Prod.fst (fun _ _ => rfl)] at hY
  have hh :
    seedEntropy F = nats ((∫ G : L.ι → ℝ,
          stoch_to_det.condH (stoch_to_det.SharedRace.sharedWinner (fun z i => posterior L i z) G)
            Prod.fst p ∂stoch_to_det.seedLaw L.ι) +
       (∫ G : L.ι → ℝ,
          stoch_to_det.condH (stoch_to_det.SharedRace.sharedWinner (fun z i => posterior L i z) G)
            Prod.snd p ∂stoch_to_det.seedLaw L.ι)) := by
      unfold seedEntropy
      simp only [condHNat_eq, ← nats_add]
      simp only [nats]
      rw [hw, race_finite_expectation, integral_const_mul, integral_add]
      · exact Solution.Olson.integrable_sharedWinner_code _ (fun A => stoch_to_det.condH A Prod.fst p)
      · exact Solution.Olson.integrable_sharedWinner_code _ (fun A => stoch_to_det.condH A Prod.snd p)
  rw [hh, nats_add]
  have hsum := nats_le_nats_iff.mpr (add_le_add hX hY)
  have hbd (c : ℝ) : bits c * nats (mismatch L) = gammaPrice c * mismatch L := by
    rw [← nats_mul_left, mul_comm (bits c) _, nats_mul_left, hc, mul_comm]
  simp only [nats_add, nats_mul_left, hbd] at hsum
  simp only [condMINat_eq]
  convert hsum using 1
  ring

lemma race_gibbs_nats {Ω κ : Type} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {μ : Ω → ℝ} (hμ : stoch_to_det.IsPMF μ) (A : Ω → κ)
    {q : κ → ℝ} (hq : stoch_to_det.IsPMF q) (hqpos : ∀ i, 0 < q i) :
    HNat (stoch_to_det.push A μ) ≤
      ∑ z, μ z * Real.log (1 / q (A z)) := by
  have hg := stoch_to_det.SharedRace.H_push_le_expected_crossEntropy hμ A hq hqpos
  have hl := nats_le_nats_iff.mpr hg
  have heq : nats (∑ z, μ z * stoch_to_det.lg (1 / q (A z))) =
      ∑ z, μ z * Real.log (1 / q (A z)) := by
    unfold nats
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [stoch_to_det.lg_eq_log_div]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rwa [heq] at hl

/-- Fixed-seed Gibbs and finite source averaging; the auxiliary seed changes only the reference. -/
lemma race_entropy_from_reference {Ω κ Ξ : Type} [Fintype Ω] [Fintype κ]
    [DecidableEq Ω] [DecidableEq κ] [Nonempty κ] [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (a c : ℝ) {μ : Ω → ℝ} {r : Ω → κ → ℝ}
    (hμ : stoch_to_det.IsPMF μ)
    (hr : ∀ z, μ z ≠ 0 → stoch_to_det.IsPMF (r z))
    (hrpos : ∀ z, μ z ≠ 0 → ∀ i, 0 < r z i)
    (Q : (κ → ℝ) × Ξ → κ → ℝ)
    (hQ : ∀ᵐ w ∂(stoch_to_det.seedLaw κ).prod ν,
      stoch_to_det.IsPMF (Q w) ∧ ∀ i, 0 < Q w i)
    (hInt : ∀ z, μ z ≠ 0 → Integrable
      (fun w : (κ → ℝ) × Ξ =>
        Real.log (1 / Q w (stoch_to_det.SharedRace.sharedWinner r w.1 z)))
      ((stoch_to_det.seedLaw κ).prod ν))
    (hLoss : ∀ z, μ z ≠ 0 →
      (∫ w : (κ → ℝ) × Ξ,
        Real.log (1 / Q w (stoch_to_det.SharedRace.sharedWinner r w.1 z))
          ∂(stoch_to_det.seedLaw κ).prod ν) ≤
      a * (∑ i, r z i * Real.log (r z i / stoch_to_det.SharedRace.posteriorMean μ r i)) +
      c * (1 - ∑ i, (r z i)^2)) :
    sharedRaceEntropyNat μ r ≤
      a * (MINat Prod.fst Prod.snd
        (stoch_to_det.SharedRace.posteriorJoint μ r)) +
      c * stoch_to_det.SharedRace.categoricalMismatch μ r := by
  let ρ := (stoch_to_det.seedLaw κ).prod ν
  let loss : Ω → (κ → ℝ) × Ξ → ℝ := fun z w =>
    Real.log (1 / Q w (stoch_to_det.SharedRace.sharedWinner r w.1 z))
  have hzInt (z : Ω) : Integrable (fun w => μ z * loss z w) ρ := by
    by_cases hz : μ z = 0
    · simp only [hz, zero_mul]
      exact integrable_const 0
    · exact (hInt z hz).const_mul (μ z)
  have hsumInt : Integrable (fun w => ∑ z, μ z * loss z w) ρ :=
    integrable_finsetSum _ (fun z _ => hzInt z)
  have hHInt : Integrable (fun w : (κ → ℝ) × Ξ =>
      HNat (stoch_to_det.push
        (stoch_to_det.SharedRace.sharedWinner r w.1) μ)) ρ :=
    by
      simpa only [HNat_eq, nats, mul_one] using
        ((Solution.Olson.integrable_sharedWinner_code r
      (fun A => stoch_to_det.H (stoch_to_det.push A μ))).const_mul ((nats 1))).comp_fst ν
  have hGibbs : (∫ w : (κ → ℝ) × Ξ,
      HNat (stoch_to_det.push
        (stoch_to_det.SharedRace.sharedWinner r w.1) μ) ∂ρ) ≤
      ∫ w, ∑ z, μ z * loss z w ∂ρ := by
    apply integral_mono_ae hHInt hsumInt
    filter_upwards [hQ] with w hw
    exact race_gibbs_nats hμ (stoch_to_det.SharedRace.sharedWinner r w.1) hw.1 hw.2
  have hleft : (∫ w : (κ → ℝ) × Ξ,
      HNat (stoch_to_det.push
        (stoch_to_det.SharedRace.sharedWinner r w.1) μ) ∂ρ) =
      sharedRaceEntropyNat μ r := by
    rw [integral_prod _ hHInt]
    simp only [HNat_eq, sharedRaceEntropyNat_eq, nats]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_const_mul]
    rfl
  rw [hleft, integral_finsetSum _ (fun z _ => hzInt z)] at hGibbs
  have hbound (z : Ω) : (∫ w, μ z * loss z w ∂ρ) ≤
      μ z * (a * (∑ i, r z i * Real.log
        (r z i / stoch_to_det.SharedRace.posteriorMean μ r i)) +
        c * (1 - ∑ i, (r z i)^2)) := by
    by_cases hz : μ z = 0
    · simp [hz]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hLoss z hz) (hμ.nonneg z)
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset Ω)) => hbound z)
  have hright : (∑ z, μ z *
      (a * (∑ i, r z i * Real.log (r z i / stoch_to_det.SharedRace.posteriorMean μ r i)) +
      c * (1 - ∑ i, (r z i)^2))) =
      a * (MINat Prod.fst Prod.snd
        (stoch_to_det.SharedRace.posteriorJoint μ r)) +
      c * stoch_to_det.SharedRace.categoricalMismatch μ r := by
    have hkl := stoch_to_det.SharedRace.posteriorMI_mul_logTwo_eq_expectedKL hμ hr hrpos
    change MINat Prod.fst Prod.snd
      (stoch_to_det.SharedRace.posteriorJoint μ r) = _ at hkl
    rw [hkl]
    unfold stoch_to_det.SharedRace.categoricalMismatch
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  exact hGibbs.trans (hsum.trans_eq hright)

/-- The max only totalizes invalid appendage sequences; it is inactive a.s. for positive spacings. -/
lemma race_reference_isPMF {κ : Type} [Fintype κ] [Nonempty κ]
    (π : κ → ℝ) (hπpos : ∀ i, 0 < π i) (a : ℝ)
    (w : (κ → ℝ) × (κ → ℕ → ℝ)) :
    let S : κ → ℝ := fun i => (π i)^a * (Real.exp (-w.1 i))^(-a) *
      (1 + max 0 (tailSum a (Real.exp (-w.1 i)) (w.2 i)))
    let Q : κ → ℝ := fun i => S i / ∑ k, S k
    stoch_to_det.IsPMF Q ∧ ∀ i, 0 < Q i := by
  dsimp only
  let S : κ → ℝ := fun i => (π i)^a * (Real.exp (-w.1 i))^(-a) *
    (1 + max 0 (tailSum a (Real.exp (-w.1 i)) (w.2 i)))
  have hS (i : κ) : 0 < S i := by
    have hπ := hπpos i
    dsimp [S]
    positivity
  have hs : 0 < ∑ k, S k := Finset.sum_pos (fun k _ => hS k) Finset.univ_nonempty
  refine ⟨⟨(fun i => (div_pos (hS i) hs).le), ?_⟩, fun i => div_pos (hS i) hs⟩
  change (∑ i, S i / ∑ k, S k) = 1
  rw [← Finset.sum_div, div_self hs.ne']

end

end Solution.Olson
