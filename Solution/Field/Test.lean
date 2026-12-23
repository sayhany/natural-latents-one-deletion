import Solution.Field.Stein.Walk
import Solution.Field.Subcube

/-!
# Averaging the paired loss

Apply the random walk estimate on each uniform subcube and average
the mask. The expected number of fixed signs is the sum of absolute
marginal means.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n : ℕ} {r : Cube n → ℝ} {q : Fin n → Bit → ℝ} {c : ℝ}

def FairPrice (n : ℕ) (a : ℝ) := a ≤ 2493/25000 ∧
  ∀ (S : Finset (Fin n)) (j : Regime) (c : ℝ),
    7/15 ≤ (S.card:ℝ)*(n:ℝ)⁻¹ → -(24/25)*((S.card:ℝ)*(n:ℝ)⁻¹) ≤ c → Applies j ((S.card:ℝ)*(n:ℝ)⁻¹) c →
    a - 187/1000 * (1 - (S.card:ℝ)*(n:ℝ)⁻¹) - charge j (tilt (min c 0)) ≤
      fairMean S (fun x => base j ((S.card:ℝ)*(n:ℝ)⁻¹) c (7/20 * (n:ℝ)⁻¹ * x^2))

lemma average_mono (S : Finset (Fin n)) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    fairMean S f ≤ fairMean S g :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h _) ((fair_pmf n).nonneg u)

lemma fair_curve_nn (S : Finset (Fin n)) (c : ℝ) :
    0 ≤ fairMean S (fun x => curve c (7/20 * (n:ℝ)⁻¹ * x^2)) := by
  apply sum_nonneg
  intro u _
  exact mul_nonneg ((fair_pmf n).nonneg _) (le_min (by norm_num) (loss_nonneg _))

lemma low_intercept (S : Finset (Fin n)) {u : ℝ}
    (he : u = (S.card:ℝ)*(n:ℝ)⁻¹) (hu : 7/15 ≤ u) (hu' : u ≤ 1)
    (hc : c ≤ -(24/25)*u) :
    2493/25000 - 187/1000*(1-u) ≤ fairMean S (fun x => curve c (7/20*(n:ℝ)⁻¹*x^2)) := by
  let z := -(24/25)*u
  let a := 264/1000-46/125*(1+z)
  have hx : -(1:ℝ) ≤ z := by unfold z; linarith only [hu']
  have hz : z ≤ 0 := by unfold z; linarith only [hu]
  have ha : a ≤ loss z := by
    have hlo : 264/1000 ≤ loss (-1) := by
      rw [loss,exp_neg]
      have he : (exp 1)⁻¹ ≤ 46/125 := by
        rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
        linarith only [exp_one_gt_d9]
      linarith only [he]
    unfold a
    linarith only [hlo,loss_slope hx]
  have ha' : a ≤ 1/2 := by unfold a; linarith only [hx]
  apply le_trans _ (average_mono S (f := fun x => a-46/125*(7/20*(n:ℝ)⁻¹*x^2))
    (fun x => curve_line hx hz ha ha' hc (by positivity)))
  have hh := Stein.second S
  rw [fairMean] at hh
  simp only [fairMean, mul_sub, sum_sub_distrib, ← sum_mul,
    mul_left_comm (fair n _) ((46:ℝ)/125), mul_left_comm (fair n _) (7/20 * (n:ℝ)⁻¹),
    ← mul_sum, mass_one (fair_pmf _), hh]
  unfold a z
  linarith only [he,hu]

variable {a : ℝ}

lemma choose_band {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 13/50) :
    ∃ j : Band, j.rates.lo ≤ y ∧ y ≤ j.rates.hi := by
  rcases le_total y (1/50) with h0|h0
  · exact ⟨.slim,hy,h0⟩
  rcases le_total y (1/25) with h1|h1
  · exact ⟨.light,h0,h1⟩
  rcases le_total y (3/50) with h2|h2
  · exact ⟨.mid,h1,h2⟩
  rcases le_total y (9/100) with h3|h3
  · exact ⟨.upper,h2,h3⟩
  rcases le_total y (7/50) with h4|h4
  · exact ⟨.heavy,h3,h4⟩
  rcases le_total y (1/5) with h5|h5
  · exact ⟨.large,h4,h5⟩
  exact ⟨.last,h5,hy'⟩

lemma mask_bound (test : FairPrice n a)
    (he : ∀ x, r x ≠ 0 → |center (r x) (tensor q x) - phase q c x| ≤ 1/1000000)
    (m : Cube n) :
    (a-1/1000000) - 187/1000*(1-((live m).card:ℝ)*(n:ℝ)⁻¹) ≤
      ∑ u, fair n u * pairedCost q r (draw q m u) := by
  let u := ((live m).card:ℝ)*(n:ℝ)⁻¹
  rcases le_total (7/15) u with hu|hu
  · have hu' : u ≤ 1 := by
      by_cases hn : n = 0
      · simp [u,hn]
      rw [show u = (live m).card / (n:ℝ) by unfold u; ring]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast
        (show (live m).card ≤ n by simpa using card_le_univ (live m)))
    rcases le_total (offset q c m) (-(24/25)*u) with hlo|hlo
    · have h := low_intercept (live m) rfl hu hu' hlo
      linarith only [h,test.1,subcube_average he m]
    have ht := fun j => test.2 (live m) j (offset q c m) hu hlo
    rcases le_total u (3/4) with hf|hf
    · have ha := ht .plain hf
      simp only [base,charge] at ha
      linarith only [ha,subcube_average he m]
    rcases le_total (offset q c m) (-(63/100)) with hc|hc
    · have ha := ht .low ⟨hf,hc⟩
      simp only [base,charge] at ha
      linarith only [ha,subcube_average he m]
    let z := tilt (min (offset q c m) 0)
    rcases le_total (energy (slope q m) (live m)) (13/50) with hv|hv
    · have hn : 0 ≤ energy (slope q m) (live m) := sum_nonneg fun _ _ => sq_nonneg _
      obtain ⟨j,h₁,h₂⟩ := choose_band hn hv
      have ha := ht (.part j) ⟨hf,hc⟩
      have hb := bonus_average he m (j := .part j) (B := j.fee) (f₀ := u)
        (fun hs => band_cost j (by linarith only [hu]) hc hs) (fee_mean j h₁ h₂)
      unfold u at hb
      rw [charge] at ha
      linarith only [ha,hb]
    have hr : -(21/100) ≤ z := tilt_lower (le_min hc (by norm_num))
    obtain ⟨t,ht',hz⟩ := wide_mean hv hr
    have ha := ht .wide ⟨hf,hc⟩
    have hb := bonus_average he m (j := .wide) (f₀ := u) (B := fun v => wideBonus z (t*v))
      (fun hs => wide_cost hc hs ht') hz
    unfold u z at hb
    rw [charge] at ha
    linarith only [ha,hb]
  unfold u at hu
  linarith only [hu,test.1,fair_curve_nn (live m) (offset q c m),subcube_average he m]

lemma averaged_bound (hn : 0 < n) (test : FairPrice n a) (hq : ∀ i, IsPMF (q i))
    (he : ∀ x, r x ≠ 0 → |center (r x) (tensor q x) - phase q c x| ≤ 1/1000000) :
    (a-1/1000000) * n - 187/1000 * bias q ≤
      (n:ℝ) * ∑ x, tensor q x * pairedCost q r x := by
  have hp : 0 < (n:ℝ) := by positivity
  have hm (m : Cube n) :
      ((a-1/1000000)*n - 187/1000 * ((n:ℝ) - (live m).card)) * maskLaw q m ≤
        (n:ℝ) * (maskLaw q m * ∑ u, fair n u * pairedCost q r (draw q m u)) := by
    have ht := mul_le_mul_of_nonneg_left (mask_bound test he m) hp.le
    rw [mul_sub, mul_left_comm (n:ℝ) (187/1000), mul_sub (n:ℝ) 1, mul_one,
      mul_left_comm (n:ℝ) ((live m).card:ℝ), mul_inv_cancel₀ hp.ne'] at ht
    linarith only [mul_le_mul_of_nonneg_left ht ((mask_pmf hq).nonneg m)]
  have hs := sum_le_sum (s := univ) fun m _ => hm m
  simp only [sub_mul,mul_assoc, sum_sub_distrib, ← mul_sum, mul_comm ((live _).card:ℝ) (maskLaw _ _),
    mean_live hq, mass_one (mask_pmf hq)] at hs
  rw [draw_mean hq]
  linarith only [hs]

end
end Solution.Field
