import Solution.Baseline
import Solution.Two
import Solution.FiniteLaw.Examples
import Solution.Field.Estimate
import Solution.Field.Stein.Price

/-!
# The one-deletion constant grows linearly

Couple n visible binary spins to a finite collection of hidden spins.
The posterior given the surviving coordinates admits a simple predictor.
On each deterministic cell, pair opposite words on a uniform
subcube. Control the linear part of the log likelihood using its
second and fourth moments.

Conversely, apply the entropy inequality for an optimal pair
component to the successive prefixes of the word. A calibrated
posterior race then gives a linear upper bound independent of the
alphabet, so the growth exponent is optimal.
-/

namespace Solution
open stoch_to_det A2Challenge Signals

theorem upper_2 : A2Challenge.Upper_2 := by
  intro k p hp
  exact Two.upper hp

theorem lower_2 : A2Challenge.Lower_2 := FiniteLaw.two 0

theorem lower_3 : A2Challenge.Lower_3 := FiniteLaw.three 1 le_rfl

theorem lower_4 : A2Challenge.Lower_4 := FiniteLaw.four 2 le_rfl

theorem linear_upper (j : ℕ) : UpperAt j (43 / 2 * ((j : ℝ) + 2) - 4 / 5) := by
  intro k p hp
  have : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  have ht : 0 ≤ tau p := le_ciInf fun V => V.deletionMaxScore_nonneg
  by_cases hj : j = 0
  · subst j
    exact (upper_2 k p hp).trans (mul_le_mul_of_nonneg_right (by norm_num) ht)
  have h := Replicas.linear_upper (n := j + 2) hp (by omega)
  push_cast at h
  exact h

lemma lower_mono {j : ℕ} {a b : ℝ} (hle : a ≤ b) (hb : LowerAt j b) : LowerAt j a := by
  obtain ⟨k, p, hp, h⟩ := hb
  have : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  have ht : 0 ≤ tau p := le_ciInf (fun V => V.deletionMaxScore_nonneg)
  exact ⟨k, p, hp, (mul_le_mul_of_nonneg_right hle ht).trans_lt h⟩

/-- One binary law witnesses both the linear gap and an absolute separation in bits. -/
theorem binary_gap (j : ℕ) :
    ∃ p : Law j 1, IsPMF p ∧ 3/10 * ((j:ℝ)+2) * tau p < T p ∧
      1/7 < T p ∧ ((j:ℝ)+2) * tau p < 101/200 := by
  rcases le_or_gt j 10 with h|h
  · exact FiniteLaw.small_gap j h
  have ht : 11 ≤ (j:ℝ) := by exact_mod_cast (show 11 ≤ j by omega)
  have hn : 0 < (j:ℝ)+2 := by positivity
  obtain ⟨p,hp,he,hl,hu⟩ := Field.separation (n := j + 2) (by omega)
    (Field.Stein.price (by omega)) (a := 3 / 10 * ((j:ℝ)+2)) (by positivity)
    (Field.saving (by omega)) (by
      unfold Field.rate
      push_cast
      field_simp
      nlinarith only [ht,sq_nonneg ((j:ℝ)-11)])
  unfold Field.rate at hl
  push_cast at hl hu
  have hlog := Real.log_pos one_lt_two
  have hT : 1/7 < T p := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((j:ℝ)+2) * Real.log 2 by positivity)
    apply lt_of_lt_of_le _ hl
    have hmul := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn.le
    rw [show (111/100 * (2493/25000 - 44/625*((j:ℝ)+2)⁻¹ - 1/1000000) -
      5640/1000000)*((j:ℝ)+2) = 0.10504809*((j:ℝ)+2) - 0.078144 by field_simp; ring]
    linarith only [hmul,ht]
  have hu' : ((j:ℝ)+2) * tau p < 101/200 := by
    apply lt_of_mul_lt_mul_left _ hlog.le
    change Real.log 2 * (((j:ℝ)+2) * deletionMaxTau (m := 1) p) < _
    linarith only [hu,Real.log_two_gt_d9,show 0 ≤ (741:ℝ)/1000 / ((j:ℝ)+2) by positivity]
  exact ⟨p,hp,he,hT,hu'⟩

/-- Linear separation on the binary cube, in every dimension. -/
theorem linear_lower (j : ℕ) : LowerAt j (3 / 10 * ((j : ℝ) + 2)) := by
  obtain ⟨p,hp,he,_⟩ := binary_gap j
  exact ⟨1,p,hp,he⟩

theorem combined_lower (j : ℕ) (hj : 2 ≤ j) :
    LowerAt j (max (1043 / 250) (3 / 10 * ((j : ℝ) + 2))) := by
  rcases le_total (1043 / 250) (3 / 10 * ((j : ℝ) + 2)) with h|h
  · rw [max_eq_right h]
    exact linear_lower j
  · rw [max_eq_left h]
    exact FiniteLaw.four j hj

theorem lower_46 : A2Challenge.Lower_46 := by
  obtain ⟨p,hp,he,_⟩ := Field.separation (n := 46) (by decide) (Field.Stein.price (by decide))
    (a := 2793/200)
    (by norm_num) (r := 63/50) (by norm_num [Field.Saving]) (by norm_num [Field.rate])
  exact ⟨1,p,hp,he⟩

/-- Every dimension from 46 onwards separates from dimension two. -/
theorem beyond_two (j : ℕ) (hj : 44 ≤ j) : LowerAt j (2793 / 200) := by
  rcases hj.eq_or_lt with rfl | h
  · exact lower_46
  have hh : 45 ≤ (j:ℝ) := by exact_mod_cast (show 45 ≤ j by omega)
  exact lower_mono (by linarith) (linear_lower j)

theorem lower_64 : A2Challenge.Lower_64 := by
  obtain ⟨p,hp,he,_⟩ := Field.separation (n := 64) (by decide) (Field.Stein.price (by decide))
    (a := 3879/200)
    (by norm_num) (r := 169/125) (by norm_num [Field.Saving]) (by norm_num [Field.rate])
  exact ⟨1,p,hp,he⟩

/-- No positive coefficient permits a superlinear growth exponent. -/
theorem exponent_le_one {c e : ℝ} (hc : 0 < c) (h : GrowsAt c e) : e ≤ 1 := by
  by_contra! he
  have he' := sub_pos.mpr he
  obtain ⟨j, hj⟩ := exists_nat_gt ((43 / 2 / c) ^ (e - 1)⁻¹)
  let n := (j : ℝ) + 2
  have hn : 0 < n := by unfold n; positivity
  have ht : 43 / 2 / c ≤ n ^ (e - 1) :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) hn.le he').mp (by unfold n; linarith)
  rw [Real.rpow_sub hn, Real.rpow_one, div_le_div_iff₀ hc hn] at ht
  have hb : LowerAt j (43 / 2 * n - 4 / 5) :=
    lower_mono (by rw [mul_comm c]; linarith only [ht]) (h j)
  obtain ⟨k,p,hp,hl⟩ := hb
  exact (linear_upper j k p hp).not_gt hl

theorem growth_iff {c : ℝ} (hc : 0 < c) (hu : c ≤ 3 / 10) (e : ℝ) :
    GrowsAt c e ↔ e ≤ 1 := by
  refine ⟨exponent_le_one hc, fun he j => lower_mono ?_ (linear_lower j)⟩
  have hn : 1 ≤ (j:ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hr := Real.rpow_le_rpow_of_exponent_le hn he
  rw [Real.rpow_one] at hr
  exact mul_le_mul hu hr (by positivity) (by norm_num)

theorem growth : A2Challenge.Growth := by
  apply (growth_iff (by norm_num) le_rfl _).mpr
  norm_num

/-- The greatest admissible real exponent, allowing any positive coefficient. -/
theorem optimal_exponent : IsGreatest {e : ℝ | ∃ c : ℝ, 0 < c ∧ GrowsAt c e} 1 := by
  refine ⟨⟨3/10, by norm_num, by simpa [A2Challenge.Growth] using growth⟩, ?_⟩
  rintro e ⟨c,hc,h⟩
  exact exponent_le_one hc h

/-- Even at arbitrarily small stochastic cost, the hard cost can exceed one seventh of a bit. -/
theorem arbitrary_gap (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (j : ℕ) (p : Law j 1), IsPMF p ∧ tau p < ε ∧ 1/7 < T p ∧ c * tau p < T p := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max (5*c) (101/200/ε))
  obtain ⟨p,hp,h,hl,hu⟩ := binary_gap j
  obtain ⟨hc,ht⟩ := max_lt_iff.mp hj
  have hn : 0 ≤ (j:ℝ) := by positivity
  have : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  have htau : 0 ≤ tau p := le_ciInf fun V => V.deletionMaxScore_nonneg
  refine ⟨j,p,hp,?_,hl,(mul_le_mul_of_nonneg_right ?_ htau).trans_lt h⟩
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ (j:ℝ)+2 by positivity)
    linarith only [hu, (div_lt_iff₀ hε).mp ht, hε]
  · linarith only [hn,hc]

theorem resolution : A2Challenge.Resolution := by
  intro c
  obtain ⟨j,p,hp,_,_,h⟩ := arbitrary_gap c one_pos
  exact ⟨j,1,p,hp,h⟩

end Solution
