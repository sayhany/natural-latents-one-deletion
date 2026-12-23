import Solution.Field.Correlation

/-!
# Prediction from a slightly enlarged surviving sum

For a missing spin use 0.7 times the sum of the surviving spins
divided by n. The visible second moment then gives a useful reduction
of the stochastic score in the smaller dimensions.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n m : ℕ} {g : ℝ}

def residual (n : ℕ) (f : ℝ) :=
  (1 + 7/10/n)^2 - 7/10/n*(13/10+7/5/n)*f

def Saving (n : ℕ) (r : ℝ) :=
  ((r + 7/5)*n + 49/100) * (900014/10000000*n + 9099986/10000000) ≤
    (91/100*n+98/100) * (3/10*n+7/10)

lemma saving (hn : 13 ≤ n) : Saving n (741/1000) := by
  have hn' : (13:ℝ) ≤ n := by exact_mod_cast hn
  unfold Saving
  nlinarith only [hn',sq_nonneg ((n:ℝ)-13)]

lemma residual_le {r : ℝ} (hn : 0 < n) (h : 10 * n * m * g^2 = 7)
    (hm : 1000000 * (n:ℝ)^2 ≤ m) (hs : Saving n r) :
    residual n (factor n m g) ≤ 1-r/n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he := hs.trans (mul_le_mul_of_nonneg_left (factor_bound hn h hm) (by positivity))
  have ht : (r + 7/5)*n + 49/100 ≤ (91/100*n+98/100)*factor n m g := by
    apply le_of_mul_le_mul_right _ (show 0 < 900014/10000000*(n:ℝ)+9099986/10000000 by positivity)
    linarith only [he]
  unfold residual
  field_simp
  linarith only [ht]

def prediction (D : DeletionSet n 1) (x : Cube n) :=
  (1+7/10/n) * without D (rest D x)

lemma mean_residual (m : ℕ) (g : ℝ) (h : 0 < n) (D : DeletionSet n 1) :
    ∑ x, source n m g x * (prediction D x - totalSpin x)^2 =
      residual n (factor n m g) := by
  obtain ⟨i,rfl⟩ := exists_drop D
  have hp : (0:ℝ) < n := by positivity
  let a := (7:ℝ)/10/n
  have he (x : Cube n) :
      source n m g x * (prediction (dropOne i) x - totalSpin x)^2 =
      (1+a)^2 * source n m g x + a^2 * (source n m g x * totalSpin x ^ 2) -
        2*a*(1+a) * (source n m g x * (spin (x i) * totalSpin x)) := by
    rw [prediction, without_rest, without_eq]
    unfold a
    linear_combination source n m g x * (1+7/10/n)^2 * spin_sq (x i)
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,mass_one (source_pmf _ _ _),
    source_second,source_overlap]
  unfold residual factor a
  field_simp
  ring

lemma predict_bound (m : ℕ) (g : ℝ) (hn : 0 < n) (D : DeletionSet n 1) :
    let V := model n m g
    log 2 * condMI (fun w : V.ι × Cube n => w.1) (fun w => deletedBlockView D w.2)
      (fun w => rest D w.2) V.joint ≤ m * g ^ 2 / 2 * residual n (factor n m g) := by
  intro V
  let f : Cube n → Cube m → ℝ := fun x => branch m (g * totalSpin x)
  let d : Cube n → Cube m → ℝ := fun x => branch m (g * ((1+7/10/n)*without D x))
  have hh := predict_cost V D f d (fun _ _ => branch_pos _ _) (fun _ => branch_pmf _ _)
    (fun _ _ => branch_pos _ _) (fun y x => bayes g x y)
  apply hh.trans
  rw [← mean_residual m g hn D,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have ht := branch_divg m (g * totalSpin x) (g * prediction D x)
  have hv := mul_le_mul_of_nonneg_left ht (source_pos m g x).le
  exact hv.trans_eq (by ring)

theorem stochastic_bound [Nonempty (DeletionSet n 1)] {r : ℝ} (n' : 0 < n)
    (h : 10 * n * m * g^2 = 7) (hm : 1000000 * (n:ℝ)^2 ≤ m) (hs : Saving n r) :
    n * log 2 * deletionMaxTau (m := 1) (source n m g) ≤ 7 / 20 * (1-r/n) := by
  let V := model n m g
  have ht (v : V.ι) : tc (V.comp v) = 0 := tc_tensor (fun _ => coin_pmf _)
  have hb : BddBelow (Set.range fun W : NLatent (source n m g) => W.deletionMaxScore (m := 1)) :=
    ⟨0, by rintro _ ⟨W, rfl⟩; exact W.deletionMaxScore_nonneg⟩
  have hn : (0:ℝ) < n := by exact_mod_cast n'
  have hl := log_pos one_lt_two
  apply (mul_le_mul_of_nonneg_left (ciInf_le hb V) (mul_pos hn hl).le).trans
  rw [NLatent.deletionMaxScore, tc_prior]
  simp only [ht, mul_zero, sum_const_zero, zero_add]
  rw [← le_div_iff₀' (mul_pos hn hl)]
  apply sup'_le
  intro D _
  rw [le_div_iff₀' (mul_pos hn hl)]
  have he := mul_le_mul_of_nonneg_left (predict_bound m g n' D) hn.le
  have hi : (n:ℝ) * (m * g^2 / 2) = 7/20 := by linarith only [h]
  rw [← mul_assoc (n:ℝ) (m*g^2/2),hi] at he
  linarith only [he,residual_le n' h hm hs]

end
end Solution.Field
