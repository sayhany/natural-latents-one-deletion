import Solution.Olson.Pricing
import Solution.Coarse.Input
import Solution.Coarse.Limit

/-!
# Two reference exponents for a common winner

Charge the two conditional entropies of a common calibrated map
at different exponents. Interpolate the resulting estimates at
weights 3/4 and 1 to use the first coordinate saving for each n.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Solution.Compress Solution.Olson
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {p : Source n α → ℝ}

theorem priced (V : NLatent p) (D : CommonSetup V.posteriorPairLaw)
    {a b t u K : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : b = a+t/2)
    (hu : 0 ≤ u) (hcap : gammaPriceCap a + gammaPriceCap b ≤ u)
    (hP : 187/1600*(2*t) + 2*u*(1+2*(9/100)) ≤ 187/1600*K)
    (hQ : 187/1600*(2*b) + 2*u*(9/100) ≤ 187/1600*K) (hK : 0 ≤ K) :
    ∃ F : CalibratedSeededFamily D.L,
      t*(2*pairInfo V D.L + sourceInfo V D.L) + 2*meanCost F ≤ 2*K*V.replicaDefect := by
  have hp := V.posteriorPairLaw_isPMF
  obtain ⟨F,hF⟩ := race_of_single_law hp D.L D.rows_pos a b ha hb
    (fun c h μ r hμ hr hpos => race_single_law c h hμ hr hpos)
  refine ⟨F,nats_le_nats_iff.mp ?_⟩
  have hj : gammaPrice a + gammaPrice b ≤ u :=
    (add_le_add (racePrice_lt_capC3b a ha).le (racePrice_lt_capC3b b hb).le).trans hcap
  have hd : 0 ≤ mismatch D.L :=
    SharedRace.categoricalMismatch_nonneg_of_support hp
      (fun z hz => race_posterior_isPMF hp D.L z hz)
  have hh : seedEntropy F ≤ a * nats (sourceInfo V D.L) +
      b * nats (latentInfo V D.L) + u * mismatch D.L :=
    hF.trans (add_le_add_right (mul_le_mul_of_nonneg_right hj hd) _)
  have ht := nats_le_nats_iff.mpr (tau_le_score V.posteriorPairLatent)
  rw [V.posteriorPairLatent_score,nats_mul_left] at ht
  have he : mediation D.L + redundancy D.L ≤ 2*nats V.replicaDefect := D.attained.le.trans ht
  have hcharge := setup_charge hp D
  have hM : 0 ≤ mediation D.L := nats_nonneg_iff.mpr
    (condMI_nonneg D.L.joint_isPMF (fun w => w.2.1) (fun w => w.2.2) Prod.fst)
  have hJ : 0 ≤ redundancy D.L := nats_nonneg_iff.mpr (add_nonneg
    (condMI_nonneg D.L.joint_isPMF Prod.fst (fun w => w.2.1) (fun w => w.2.2))
    (condMI_nonneg D.L.joint_isPMF Prod.fst (fun w => w.2.2) (fun w => w.2.1)))
  have hpair : nats (pairInfo V D.L) = mediation D.L := rfl
  have hsum : nats (sourceInfo V D.L) + nats (latentInfo V D.L) = redundancy D.L :=
    (nats_add _ _).symm
  rw [nats_add,nats_mul_left,nats_add,nats_mul_left,nats_mul_left 2,nats_mul_left,mean_nats,hpair]
  subst b
  have hE : t*nats (sourceInfo V D.L) + 2*seedEntropy F ≤
      2*(a+t/2)*redundancy D.L + 2*u*mismatch D.L := by
    rw [← hsum]
    linarith only [hh]
  linarith only [hE,mul_le_mul_of_nonneg_left hcharge hu,mul_le_mul_of_nonneg_left he hK,
    mul_le_mul_of_nonneg_right hP hM,mul_le_mul_of_nonneg_right hQ hJ]

lemma interpolate_price {n u s c d m : ℝ} (hn : 3 ≤ n)
    (h₁ : (n+1)*u ≤ n*s + (n+1)*c) (h₂ : (n+1)*u ≤ n*s + (n+1)*d)
    (hc : 3/4*s + c ≤ 199/10*m) (hd : 1*s + d ≤ 41/2*m) :
    (n+1)*u ≤ (41/2*(n+1) - 12/5)*m := by
  have hp : 0 < n+1 := by linarith
  have hh : (n+1)*u ≤ (n+1)*(199/10*m) + (n-3)/4*s := by
    linarith only [h₁,mul_le_mul_of_nonneg_left hc hp.le]
  have he : (n+1)*u ≤ (n+1)*(41/2*m) - s := by
    linarith only [h₂,mul_le_mul_of_nonneg_left hd hp.le]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hn)]

variable [Inhabited α] [Nonempty (DeletionSet n 1)]

theorem weighted_bound (hp : IsPMF p) (V : NLatent p) (hn : 3 ≤ n)
    (hc : IsConnected (support V.posteriorPairLaw)) :
    ((n:ℝ)+1)*(deletionMaxT (m := 1) p - (2*conditionalTC V + worst V)) ≤
      (43/2*(n+1) - 12/5) * V.replicaDefect := by
  obtain ⟨D⟩ := exists_setup_of_connected V.posteriorPairLaw_isPMF hc
  have hD : ContactComponents D.L := ⟨D.w,D.feasible,D.contact⟩
  obtain ⟨F,hF⟩ := priced V D (a := 171/40) (b := 93/20) (t := 3/4)
    (u := 209/500) (K := 199/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gammaPriceCap]) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨G,hG⟩ := priced V D (a := 431/100) (b := 481/100) (t := 1)
    (u := 1021/2500) (K := 41/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gammaPriceCap]) (by norm_num) (by norm_num) (by norm_num)
  have hh := interpolate_price (show 3 ≤ (n:ℝ) by exact_mod_cast hn)
    (u := deletionMaxT (m := 1) p - (2*conditionalTC V + worst V + V.replicaDefect))
    (s := 2*pairInfo V D.L + sourceInfo V D.L) (c := 2*meanCost F) (d := 2*meanCost G)
    (m := V.replicaDefect)
    (by linarith only [contact_bound V D.L F hp hD])
    (by linarith only [contact_bound V D.L G hp hD]) (by linarith only [hF]) (by linarith only [hG])
  linarith only [hh]

end
end Solution.Replicas
