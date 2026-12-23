import Solution.Coarse.Price

/-!
# A linear upper bound for one deletion

Multiply the price for a posterior pair by the replica bound and
extend from connected supports by continuity. The resulting
coefficient is 1 + 21.5 n - 2.4 n / (n+1).
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Solution.Compress
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  {p : Source n α → ℝ} [Nonempty (DeletionSet n 1)] {K : ℝ}

lemma linear_per_latent (hp : IsPMF p) (hn : 3 ≤ n)
    (hk : (n+1:ℝ) + (43/2*(n+1) - 12/5)*n ≤ (n+1)*K) (V : NLatent p) :
    deletionMaxT (m := 1) p ≤ K * V.deletionMaxScore (m := 1) := by
  apply extend_bound V
  intro U hc
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 ≤ conditionalTC U := U.deletionConditionalTC_nonneg
  have hs : 0 ≤ conditionalTC U + worst U := U.deletionMaxScore_nonneg
  have hc' := weighted_bound hp U hn hc
  have hd := mul_le_mul_of_nonneg_left (defect_le (by omega) U)
    (show (0:ℝ) ≤ 43/2*(n+1) - 12/5 by linarith only [h])
  have he := mul_nonneg (show (0:ℝ) ≤ 43/2*(n+1) - 12/5 - (n+1) by linarith only [h]) ht
  change _ ≤ K*(conditionalTC U + worst U)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  linarith only [hc',hd,he,mul_le_mul_of_nonneg_right hk hs]

theorem upper_of_price (hp : IsPMF p) (hn : 3 ≤ n) (hK : 0 ≤ K)
    (hk : (n+1:ℝ) + (43/2*(n+1) - 12/5)*n ≤ (n+1)*K) :
    deletionMaxT (m := 1) p ≤ K * deletionMaxTau (m := 1) p := by
  let : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  rw [deletionMaxTau,Real.mul_iInf_of_nonneg hK]
  exact le_ciInf (linear_per_latent hp hn hk)

/-- The full saving from averaging the first step of the entropy chain. -/
theorem finite_upper (hp : IsPMF p) (hn : 3 ≤ n) :
    deletionMaxT (m := 1) p ≤
      (1 + 43/2 * n - 12/5 * n / (n+1)) * deletionMaxTau (m := 1) p := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)+1 := by positivity
  apply upper_of_price hp hn
  · rw [sub_nonneg,div_le_iff₀ hd]
    nlinarith only [h,sq_nonneg (n:ℝ)]
  · field_simp
    linarith

/-- Uniform estimate with the finite-size saving at three variables. -/
theorem linear_upper (hp : IsPMF p) (hn : 3 ≤ n) :
    deletionMaxT (m := 1) p ≤ (43/2 * n - 4/5) * deletionMaxTau (m := 1) p := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  let : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  have ht : 0 ≤ deletionMaxTau (m := 1) p :=
    le_ciInf (fun V => V.deletionMaxScore_nonneg)
  apply (finite_upper hp hn).trans
  apply mul_le_mul_of_nonneg_right _ ht
  have he : 9/5 ≤ 12/5*(n:ℝ)/(n+1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h]
  linarith only [he]

end
end Solution.Replicas
