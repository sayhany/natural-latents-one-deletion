import Solution.Field.Stein.Endpoints
import Solution.Field.Test

/-!
# The finite walk estimate in dimensions thirteen and above

The normalized walk has unit variance. Its finite difference identity
removes the stitched test from the expectation. The remaining bound
is affine in the fraction of fixed coordinates.
-/

namespace Solution.Field.Stein
open stoch_to_det Signals Finset Real
noncomputable section

variable {n : ℕ} {u c h : ℝ} {S : Finset (Fin n)} {j : Regime}

lemma base_eq (j : Regime) {s : ℝ} (hl : -1 ≤ min c 0 + s) :
    base j u c s = capLoss j u (min c 0) s := by
  cases j with
  | wide | part _ => rfl
  | plain | low =>
    simp only [base,curve,max_eq_right hl,capLoss,ceiling,roof,envelope,line,penalty,
      max_self,min_self,sub_zero]
    split
    next he => exact min_eq_right he
    next he => exact min_eq_left (not_le.mp he).le

lemma central (hc : Valid j u (min c 0)) (hh : 0 < h)
    (hd : (divisor j:ℝ)*h^2 ≤ 1) (hs : h^2 * S.card = 1) :
    target j u (tilt (min c 0)) (h^2) ≤
      fairMean S (fun x => base j u c (7/20*u*(h*x)^2)) := by
  let b := min c 0
  obtain ⟨F,G,H,hf⟩ := interpolate hc hh hd
  have hk : (7:ℝ) ≤ (divisor j:ℝ) := by cases j <;> norm_num [divisor]
  have hh' : h^2 ≤ 1/7 := by linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg h),hd]
  let f := stitched j u b F G H
  have he (x : Cube n) : fair n x * target j u (tilt b) (h^2) ≤
      fair n x * (base j u c (7/20*u*(h*walk S x)^2) + diff h f (h*walk S x)) := by
    apply mul_le_mul_of_nonneg_left _ ((fair_pmf n).nonneg x)
    have hl : -1 ≤ min c 0+7/20*u*(h*walk S x)^2 := by
      linarith only [hc.bot,hc.unit,mul_nonneg hc.nonneg (sq_nonneg (h*walk S x))]
    rw [base_eq j hl]
    exact splice_bound hf hc hc.ref.1 hc.ref.2.1 hc.ref.2.2 hh hh' (support hs x)
  have hd' := sum_le_sum (s := univ) fun x _ => he x
  simp only [← sum_mul,mass_one (fair_pmf _),one_mul,mul_add,sum_add_distrib] at hd'
  have hi := centered hs f
  unfold fairMean at hi ⊢
  unfold b at hd'
  linarith only [hi,hd']

lemma divisor_le (hn : 13 ≤ n) (hc : Valid j ((S.card:ℝ)*(n:ℝ)⁻¹) c) :
    (divisor j:ℝ) ≤ S.card := by
  have hn' : (13:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  have he : (S.card:ℝ)*(n:ℝ)⁻¹*n=S.card := by field_simp
  have ha := hc.applies
  cases j
  · have hh : (6:ℝ) < S.card := by
      linarith only [he,mul_le_mul_of_nonneg_right hc.free hp.le,hn']
    have h₆ : 6 < S.card := by exact_mod_cast hh
    norm_num [divisor]
    exact_mod_cast (show 7 ≤ S.card by omega)
  all_goals
    simp only [Applies] at ha
    have hh : (9:ℝ) < S.card := by
      linarith only [he,mul_le_mul_of_nonneg_right ha.1 hp.le,hn']
    have h₉ : 9 < S.card := by exact_mod_cast hh
    norm_num [divisor]
    exact_mod_cast (show 10 ≤ S.card by omega)

theorem price (hn : 13 ≤ n) : FairPrice n (2493/25000 - 44/625*(n:ℝ)⁻¹) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨by linarith only [inv_pos.mpr hp],?_⟩
  intro S j c hu hl hj
  let u := (S.card:ℝ)*(n:ℝ)⁻¹
  change 7/15 ≤ u at hu
  have hu' : u ≤ 1 := by
    rw [show u = S.card / (n:ℝ) by unfold u; ring]
    exact (div_le_one hp).mpr (by exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S))
  have hc : Valid j u (min c 0) := by
    refine ⟨hu,hu',le_min hl (by linarith only [hu]),min_le_right _ _,?_⟩
    cases j <;> simp only [Applies] at hj ⊢
    · exact hj
    · exact ⟨hj.1,(min_le_left c 0).trans hj.2⟩
    all_goals exact ⟨hj.1,le_min hj.2 (by norm_num)⟩
  have hk := divisor_le hn hc
  have hs : (0:ℝ) < S.card := lt_of_lt_of_le (by cases j <;> norm_num [divisor]) hk
  let h := √((S.card:ℝ)⁻¹)
  have hh : 0 < h := by unfold h; positivity
  have ha : h^2 = (S.card:ℝ)⁻¹ := sq_sqrt (by positivity)
  have hs' : h^2*S.card = 1 := by rw [ha,inv_mul_cancel₀ hs.ne']
  have hd : (divisor j:ℝ)*h^2 ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg h),hs']
  have hi := central hc hh hd hs'
  have he : u*h^2=(n:ℝ)⁻¹ := by unfold u; rw [ha]; field_simp
  have hx (x : ℝ) : 7/20*u*(h*x)^2 = 7/20*(n:ℝ)⁻¹*x^2 := by
    linear_combination 7/20*x^2 * he
  simp only [hx] at hi
  rw [target,mul_assoc (44/625) u (h^2),he] at hi
  exact hi

end
end Solution.Field.Stein
