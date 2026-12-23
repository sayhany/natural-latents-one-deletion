import Solution.Field.Boundary

/-!
# Correlation of an odd observable with a deterministic label

Allow a different test for each cell. Resampling and dividing by
n−3/10 keeps the tests in the same class. Taking a supremum pays
only the sum of the recovery costs times ten thirds.
-/

namespace Solution.Field
open stoch_to_det Signals Real Finset
noncomputable section

variable {n : ℕ} {p : Cube n → ℝ}
variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty (DeletionSet n 1)]

def recoveryCost (p : Cube n → ℝ) (code : Cube n → β) :=
  univ.sup' univ_nonempty (fun D : DeletionSet n 1 => condH code (rest D) p)

lemma rec_nn (hp : IsPMF p) (code : Cube n → β) : 0 ≤ recoveryCost p code := by
  let D : DeletionSet n 1 := Classical.choice inferInstance
  exact (FiniteInfo.condH_nonneg hp code (rest D)).trans
    (le_sup' (fun d => condH code (rest d) p) (mem_univ D))

def value (p : Cube n → ℝ) (code : Cube n → β) (f : β → Cube n → ℝ) :=
  ∑ x, p x * f (code x) x

lemma resample (hp : ∀ x, 0 < p x) (h : IsPMF p)
    (code : Cube n → β) (f : β → Cube n → ℝ) (hf : ∀ v, Regular (f v)) :
    (n:ℝ) * value p code f - ((n:ℝ)-3/10) * value p code (fun v => smooth p (f v)) ≤
      n * recoveryCost p code := by
  have hn : 1 ≤ n := by
    obtain ⟨D⟩ := (inferInstance : Nonempty (DeletionSet n 1))
    obtain ⟨i,_⟩ := exists_drop D
    have := i.isLt
    omega
  have hi (i : Fin n) : ∑ x, p x * (f (code x) x - heat p i (f (code x)) x) ≤
      recoveryCost p code := (swap_bound code hp h i f hf).trans
    (le_sup' (fun D => condH code (rest D) p) (mem_univ (dropOne i)))
  have hh := sum_le_sum (s := univ) fun i _ => hi i
  simp only [mul_sub,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [sum_comm (f := fun i x => p x * heat p i (f (code x)) x)] at hh
  unfold value smooth
  simp only [← mul_div_assoc, mul_sum, ← sum_div, mul_div_cancel₀ _ (radius_pos hn).ne']
  rw [mul_sum] at hh
  exact hh

theorem transport (hn : 1 ≤ n) (hp : ∀ x, 0 < p x) (h : IsPMF p)
    (hs : ∀ x, p (reversed x) = p x) (hc : Influence p)
    (code : Cube n → β) (f : β → Cube n → ℝ) (hf : ∀ v, Regular (f v)) :
    value p code f ≤ 10/3*n*recoveryCost p code := by
  let A := {y : ℝ | ∃ F : β → Cube n → ℝ, (∀ v, Regular (F v)) ∧ value p code F = y}
  have h₀ : value p code f ∈ A := ⟨f,hf,rfl⟩
  have hb : BddAbove A := by
    refine ⟨n, ?_⟩
    rintro y ⟨F,hF,rfl⟩
    have hu := sum_le_sum (s := univ) fun x _ =>
      mul_le_mul_of_nonneg_left ((hF (code x)).bounded x) (h.nonneg x)
    rw [← sum_mul,mass_one h,one_mul] at hu
    exact hu
  have hu : (n:ℝ)*sSup A ≤ (n-3/10:ℝ)*sSup A + n*recoveryCost p code := by
    have hn' : 0 < (n:ℝ) := by positivity
    rw [← le_div_iff₀' hn']
    apply csSup_le ⟨_,h₀⟩
    rintro y ⟨F,hF,rfl⟩
    rw [le_div_iff₀' hn']
    have hm : value p code (fun v => smooth p (F v)) ∈ A :=
      ⟨_,fun v => smooth_regular hn hp hs hc (hF v),rfl⟩
    linarith only [resample hp h code F hF,
      mul_le_mul_of_nonneg_left (le_csSup hb hm) (radius_pos hn).le]
  linarith only [hu, le_csSup hb h₀]

end
end Solution.Field
