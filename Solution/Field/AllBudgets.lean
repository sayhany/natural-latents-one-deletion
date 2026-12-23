import Solution.Field.BinaryGap
import Solution.Field.BitEntropy

/-!
# A binary lower witness for every positive deletion budget

The deterministic score can only increase as the deletion set grows.
For the two-layer source the cost of deleting a block of m spins is
at most m times the mean squared conditional magnetization.
-/

namespace Solution
open stoch_to_det Finset Signals A2Challenge
noncomputable section

namespace Field

variable {n m M : ℕ} {g : ℝ} {p : Cube n → ℝ}

/-- Fewer survivors give the decoder less information. -/
lemma hard_mono_budget {k : ℕ} [Nonempty (DeletionSet n k)] [Nonempty (DeletionSet n m)]
    (hp : IsPMF p) (hkm : k ≤ m) (hmn : m ≤ n) :
    deletionMaxT (m := k) p ≤ deletionMaxT (m := m) p := by
  conv_rhs => rw [deletionMaxT, dif_pos hp]
  apply le_ciInf
  intro code
  apply (deletionMaxT_le_code (m := k) hp code).trans
  unfold deletionMaxHardScore
  apply add_le_add le_rfl
  apply sup'_le
  intro D _
  obtain ⟨S, hS, hs⟩ := exists_superset_card_eq (s := D.val) (n := m)
    (D.property.trans_le hkm) (by simpa using hmn)
  let E : DeletionSet n m := ⟨S, hs⟩
  apply le_trans _ (le_sup' (fun d => condH code (survivorBlockView d) p) (mem_univ E))
  have he : survivorBlockView E ∘ (survivorBlockView D : Cube n → Cube n) =
      survivorBlockView E := by
    funext x i
    by_cases hi : i ∈ S
    · simp [survivorBlockView, maskOn, E, hi]
    · simp [survivorBlockView, maskOn, E, hi, show i ∉ D.val from mt (@hS i) hi]
  have h := MI_le_of_comp hp code (survivorBlockView D) (survivorBlockView E)
  rw [he] at h
  unfold MI at h
  unfold condH
  linarith only [h]

/-- A deterministic code is a feasible stochastic latent. -/
lemma tau_le_hard [Nonempty (DeletionSet n m)] (hp : IsPMF p) :
    deletionMaxTau (m := m) p ≤ deletionMaxT (m := m) p := by
  rw [deletionMaxT, dif_pos hp]
  apply le_ciInf
  intro code
  have hb : BddBelow (Set.range fun V : NLatent p => V.deletionMaxScore (m := m)) :=
    ⟨0, by rintro _ ⟨V, rfl⟩; exact V.deletionMaxScore_nonneg⟩
  apply (ciInf_le hb (NLatent.ofFunction hp code)).trans
  rw [NLatent.deletionMaxScore, tc_prior, deletionMaxHardScore, hard_tc hp code]
  apply add_le_add le_rfl
  apply sup'_le
  intro D hD
  apply le_trans _ (le_sup' (fun d => condH code (survivorBlockView d) p) hD)
  rw [NLatent.ofFunction_joint_eq_push]
  change condMI Prod.fst (fun w => deletedBlockView D w.2)
    (fun w => survivorBlockView D w.2) (push (fun x => (code x, x)) p) ≤ _
  rw [FiniteInfo.condMI_push_source]
  exact FiniteInfo.condMI_le_condH_left hp code (deletedBlockView D) (survivorBlockView D)

/-- Entropy of a masked word is bounded by the marginal entropies of the retained sites. -/
lemma mask_entropy_le (hp : IsPMF p) (S : Finset (Fin n)) :
    Hvar (maskOn S) p ≤ ∑ i ∈ S, H (marg p i) := by
  let f (i : Fin n) (x : Cube n) := maskOn S x i
  have hc : Hvar (fun _ : Cube n => (default : Bit)) p = 0 := by
    have hu : Hvar (fun _ : Cube n => ()) p = 0 := by
      simp [Hvar, H, push, mass, mass_one hp]
    rw [← hu]
    exact (FiniteInfo.Hvar_eq_of_mutual_recode hp _ _ (fun _ => ()) (fun _ => default)
      (fun _ => rfl) (fun _ => rfl)).symm
  apply (Hvar_tupleView_le_sum (κ := fun _ : Fin n => Bit) hp f).trans_eq
  calc
    _ = ∑ i ∈ S, Hvar (f i) p := (sum_subset S.subset_univ (by
      intro i _ hi
      simpa [f, maskOn, hi] using hc)).symm
    _ = _ := sum_congr rfl fun i hi => by
      simp only [f, maskOn, hi, if_true]
      rfl

/-- In bits the entropy deficit of a biased spin is at most the square of its mean. -/
lemma coin_entropy_lower (s : ℝ) : 1 - Real.tanh s ^ 2 ≤ H (coin s) := by
  have h := bit_mass (coin_pmf s)
  have he := quad_entropy (x := coin s 0)
    ⟨(coin_pos s _).le, by linarith only [h, coin_pos s 1]⟩
  have hb : 1 - coin s 0 = coin s 1 := by linarith only [h]
  have ht : 1 - Real.tanh s ^ 2 = 4 * coin s 0 * coin s 1 := by
    rw [← coin_avg]
    nlinarith only [congrArg (fun z : ℝ => z^2) h]
  rw [ht, H_neg (coin_pmf s), Fin.sum_univ_two, lg_eq_log_div, lg_eq_log_div]
  unfold entropy at he
  rw [hb] at he
  have hl := Real.log_pos one_lt_two
  field_simp
  linarith only [he]

/-- The conditional entropy of the deleted block never exceeds m bits. -/
lemma block_entropy_le (hp : IsPMF p) (D : DeletionSet n m) :
    condH (deletedBlockView D) (survivorBlockView D) p ≤ (m : ℝ) := by
  have h := MI_nonneg hp (deletedBlockView D) (survivorBlockView D)
  unfold MI at h
  calc
    _ ≤ Hvar (deletedBlockView D) p := by unfold condH; linarith only [h]
    _ ≤ ∑ i ∈ D.val, H (marg p i) := mask_entropy_le hp D.val
    _ ≤ ∑ _i ∈ D.val, (1 : ℝ) := sum_le_sum fun i _ => by
      simpa [Bit, lg] using H_le_card (marg_pmf hp i)
    _ = m := by simp [D.property]

/-- For a product branch, subtract the entropy of the surviving block
from the sum of the marginal entropies of the whole word. -/
lemma branch_entropy_lower (D : DeletionSet n m) (s : ℝ) :
    (m : ℝ) * (1 - Real.tanh s ^ 2) ≤
      condH (deletedBlockView D) (survivorBlockView D) (branch n s) := by
  have hp := branch_pmf n s
  have ht : tc (branch n s) = 0 := tc_tensor (fun _ => coin_pmf s)
  unfold tc at ht
  rw [condH, H_inj hp (deleted_survivor_injective D), ← sub_eq_zero.mp ht,
    ← sum_sdiff D.val.subset_univ]
  have hs := mask_entropy_le hp (univ \ D.val)
  have hd : ∑ i ∈ D.val, H (marg (branch n s) i) = (m : ℝ) * H (coin s) := by
    simp [branch, marg_tensor (fun _ => coin_pmf s), D.property]
  unfold survivorBlockView
  linarith only [hs, hd, mul_le_mul_of_nonneg_left (coin_entropy_lower s)
    (Nat.cast_nonneg (α := ℝ) m)]

/-- At the spin latent, each deleted site costs at most the pair correlation. -/
lemma block_information (M : ℕ) (g : ℝ) (D : DeletionSet n m) :
    let V := model n M g
    condMI (fun w : V.ι × Cube n => w.1) (fun w => deletedBlockView D w.2)
      (fun w => survivorBlockView D w.2) V.joint ≤ m * correlation n M g := by
  intro V
  let f : Fin 1 → Cube n → Cube n := fun _ => deletedBlockView D
  let k : Fin 1 → Cube n → Cube n := fun _ => survivorBlockView D
  apply (V.condMI_view (f := f) (g := k) 0).trans_le
  have ha : (m : ℝ) * (1 - correlation n M g) ≤
      ∑ v, V.prior v * condH (f 0) (k 0) (V.comp v) := by
    calc
      _ = ∑ y : Cube M, source M n g y *
          ((m : ℝ) * (1 - Real.tanh (g * totalSpin y) ^ 2)) := by
        simp only [mul_left_comm (source _ _ _ _) (m:ℝ), ← mul_sum, mul_sub,
          mul_one, sum_sub_distrib, ← sum_mul, mass_one (source_pmf _ _ _), one_mul, correlation]
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (branch_entropy_lower D (g * totalSpin y)) (source_pos _ _ y).le
  have hb : condH (f 0) (k 0) (source n M g) ≤ (m:ℝ) :=
    block_entropy_le (source_pmf _ _ _) D
  linarith only [ha, hb]

/-- Compute the mixed moment in both orders, then solve for the correlation. -/
lemma correlation_upper (h : 10 * (n:ℝ) * M * g^2 = 7) :
    correlation n M g ≤ 7 / (3 * (n:ℝ) + 7) := by
  have hx : correlation n M g ≤ mixed M n g := sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (tanh_moments _).1 (source_pos _ _ y).le
  have hy : mixed n M g ≤ fieldMoment n M g := sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (tanh_moments _).2.1 (source_pos _ _ x).le
  have hz : (n : ℝ) * correlation n M g ≤ 7/10 * factor n M g := by
    calc
      _ ≤ n * mixed M n g := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      _ = M * mixed n M g := mixed_symm _ _ _
      _ ≤ M * fieldMoment n M g := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
      _ = _ := by
        rw [fieldMoment_eq]
        linear_combination factor n M g / 10 * h
  unfold factor at hz
  rw [le_div_iff₀ (by positivity)]
  linarith only [hz]

/-- The finite hidden layer has zero conditional total correlation. -/
theorem stochastic_all_budgets [Nonempty (DeletionSet n m)]
    (h : 10 * (n:ℝ) * M * g^2 = 7) :
    deletionMaxTau (m := m) (source n M g) ≤ 7 * m / (3 * (n:ℝ) + 7) := by
  let V := model n M g
  have ht (v : V.ι) : tc (V.comp v) = 0 := tc_tensor (fun _ => coin_pmf _)
  have hb : BddBelow (Set.range fun W : NLatent (source n M g) => W.deletionMaxScore (m := m)) :=
    ⟨0, by rintro _ ⟨W, rfl⟩; exact W.deletionMaxScore_nonneg⟩
  apply (ciInf_le hb V).trans
  rw [NLatent.deletionMaxScore, tc_prior]
  simp only [ht, mul_zero, sum_const_zero, zero_add]
  apply sup'_le
  intro D _
  apply (block_information M g D).trans
  rw [mul_comm 7 (m:ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (correlation_upper h) (Nat.cast_nonneg _)

end Field

/-- For every positive deletion budget, a binary law witnesses the strict
lower bound 3n/(49m), with no division by the stochastic optimum. -/
theorem all_budget_lower (j m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ j + 2)
    [Nonempty (stoch_to_det.DeletionSet (j + 2) m)] :
    ∃ p : Law j 1, IsPMF p ∧
      (3 : ℝ) * ((j : ℝ) + 2) / (49 * (m : ℝ)) * deletionMaxTau (m := m) p <
        deletionMaxT (m := m) p := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm' : (0:ℝ) < m := by positivity
  rcases le_or_gt j 10 with hj | hj
  · obtain ⟨p, hp, _, ht, _⟩ := binary_gap j
    have ht' : 0 < deletionMaxT (m := m) p :=
      (show (0:ℝ) < 1/7 by norm_num).trans
        (ht.trans_le (Field.hard_mono_budget hp hm1 hmn))
    have hc : 3 * ((j:ℝ)+2) / (49 * (m:ℝ)) < 1 := by
      have hj' : (j:ℝ) ≤ 10 := by exact_mod_cast hj
      rw [div_lt_iff₀ (by positivity)]
      linarith only [hm, hj']
    exact ⟨p, hp, (mul_le_mul_of_nonneg_left (Field.tau_le_hard hp) (by positivity)).trans_lt
      (mul_lt_of_lt_one_left ht' hc)⟩
  have hn : 13 ≤ j + 2 := by omega
  obtain ⟨M, g, h, hM⟩ := Field.spin_parameters (n := j+2) (by omega)
  have hp := Field.source_pmf (j+2) M g
  have ht := Field.seventh_of_rate hn
    (Field.hard_bound (by omega) (Field.Stein.price hn) h hM)
  have hu := Field.stochastic_all_budgets (m := m) h
  refine ⟨Field.source (j+2) M g, hp, (mul_le_mul_of_nonneg_left hu (by positivity)).trans_lt
    (lt_of_le_of_lt ?_ (ht.trans_le (Field.hard_mono_budget hp hm1 hmn)))⟩
  push_cast
  field_simp
  linarith

/-- If the infimum of the deletion fractions is zero, every proposed
uniform factor fails on some binary law. No convergence is required. -/
theorem all_budget_unbounded_of_vanishing_ratio (m : ℕ → ℕ)
    (hm1 : ∀ n, 2 ≤ n → 1 ≤ m n) (hmn : ∀ n, 2 ≤ n → m n ≤ n)
    (hzero : (⨅ j : ℕ, (m (j+2) : ℝ) / ((j:ℝ)+2)) = 0) (c : ℝ) :
    ∃ (j : ℕ) (p : Law j 1), IsPMF p ∧
      letI := deletionSet_nonempty (hmn (j+2) (by omega))
      c * deletionMaxTau (m := m (j+2)) p < deletionMaxT (m := m (j+2)) p := by
  have hsmall : ∃ j : ℕ, (m (j+2) : ℝ) / ((j:ℝ)+2) < 3 / (49 * (|c|+1)) := by
    by_contra! h
    have hle : (3:ℝ) / (49 * (|c|+1)) ≤ 0 := hzero ▸ le_ciInf h
    exact (not_lt_of_ge hle) (by positivity)
  obtain ⟨j, hj⟩ := hsmall
  have hm := hm1 (j+2) (by omega)
  have hn := hmn (j+2) (by omega)
  let := deletionSet_nonempty hn
  obtain ⟨p, hp, h⟩ := all_budget_lower j _ hm hn
  let : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  have ht : 0 ≤ deletionMaxTau (m := m (j+2)) p :=
    le_ciInf fun V => V.deletionMaxScore_nonneg
  refine ⟨j, p, hp, (mul_le_mul_of_nonneg_right ?_ ht).trans_lt h⟩
  have hm' : (0:ℝ) < m (j+2) := by exact_mod_cast (show 0 < m (j+2) by omega)
  apply (le_abs_self c).trans
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hj
  rw [le_div_iff₀ (by positivity)]
  linarith only [hj, hm']

end
end Solution
