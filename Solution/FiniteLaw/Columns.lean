import Solution.FiniteLaw.Anchor

/-!
# A stochastic label from columns of weights

The columns specify joint masses. Entropies in the pinned library
are homogeneous, so normalization of a column cancels multiplication
by its prior.
-/

namespace Solution.FiniteLaw
open stoch_to_det Signals FiniteInfo Finset
noncomputable section

variable {d m k : ℕ}

structure Split (p : Fin m → ℝ) (q : Fin k → Fin m → ℝ) : Prop where
  law : IsPMF p
  valid : ∀ j, IsFinMeas (q j)
  pos : ∀ j, 0 < mass (q j)
  together : ∀ s, ∑ j, q j s = p s

variable {p : Fin m → ℝ} {q : Fin k → Fin m → ℝ} (X : Words d m) (t : ℕ)

def normalize (q : Fin m → ℝ) (i : Fin m) := (mass q)⁻¹ * q i

lemma normalized {q : Fin m → ℝ} (hq : IsFinMeas q) (hm : 0 < mass q) : IsPMF (normalize q) := by
  refine ⟨fun i => mul_nonneg (by positivity) (hq i), ?_⟩
  rw [mass]
  simp only [normalize,← mul_sum]
  exact inv_mul_cancel₀ hm.ne'

lemma reweight (q : Fin m → ℝ) (hq : 0 < mass q) :
    (fun x => mass q * push (pad X t) (normalize q) x) = push (pad X t) q := by
  rw [← push_smul]
  simp only [normalize,mul_inv_cancel_left₀ hq.ne']

def model (h : Split p q) : NLatent (push (pad X t) p) where
  ι := Fin k
  fin := inferInstance
  dec := inferInstance
  prior := fun b => mass (q b)
  comp := fun b => push (pad X t) (normalize (q b))
  prior_isPMF := by
    constructor
    · intro b; exact (h.pos b).le
    rw [mass]
    simp only [mass]
    rw [sum_comm]
    simp_rw [h.together]
    exact h.law.total
  comp_isPMF := fun j => isPMF_push (normalized (h.valid j) (h.pos j))
  mixture := by
    intro x
    have he (j : Fin k) := congrFun (reweight X t (q j) (h.pos j)) x
    simp only [he]
    unfold push
    rw [sum_comm]
    simp_rw [h.together]

lemma expectation (h : Split p q) (f : (Cube (d+t) → ℝ) → ℝ)
    (hf : ∀ u, IsFinMeas u → ∀ c, 0 ≤ c → f (fun x => c*u x) = c*f u) :
    let V := model X t h
    ∑ b, V.prior b * f (V.comp b) = ∑ b, f (push (pad X t) (q b)) := by
  intro V
  apply sum_congr rfl
  intro b _
  have hl := hf _ (isFinMeas_push (f := pad X t)
    (normalized (h.valid b) (h.pos b)).nonneg) _ (h.pos b).le
  rw [reweight X t (q b) (h.pos b)] at hl
  exact hl.symm

lemma missing_scale (u : Cube d → ℝ) (D : DeletionSet d 1) (hu : IsFinMeas u)
    (c : ℝ) (hc : 0 ≤ c) :
    missing (fun x => c*u x) D = c*missing u D := by
  simp only [missing,Hvar,push_smul,H_smul hu hc,H_smul (isFinMeas_push hu) hc,mul_sub]

def soft (p : Fin m → ℝ) (q : Fin k → Fin m → ℝ) (i : Fin d) :=
  (∑ j, dep X (q j)) + (loss X p i - ∑ j, loss X (q j) i)

theorem columns_bound [Nonempty (DeletionSet (d+t) 1)] (h : Split p q) {u : ℝ}
    (hb : ∑ j, dep X (q j) ≤ u) (hc : ∀ i, soft X p q i ≤ u) :
    deletionMaxTau (m := 1) (push (pad X t) p) ≤ u := by
  let V := model X t h
  have he : BddBelow (Set.range fun W : NLatent (push (pad X t) p) =>
      W.deletionMaxScore (m := 1)) :=
    ⟨0, by rintro _ ⟨W,rfl⟩; exact W.deletionMaxScore_nonneg⟩
  apply (ciInf_le he V).trans
  rw [NLatent.deletionMaxScore,tc_prior,
    expectation X t h tc (fun _ ha _ h₁ => tc_scale ha h₁),
    ← le_sub_iff_add_le']
  simp_rw [padded_tc]
  apply sup'_le
  intro D _
  obtain ⟨i,rfl⟩ := exists_drop D
  rw [deletion_info V,expectation X t h (fun v => missing v (dropOne i))
    (fun z => missing_scale z _),le_sub_iff_add_le']
  induction i using Fin.addCases with
  | left i =>
    simp only [padded_loss]
    exact hc i
  | right i =>
    simpa only [padded_zero,sum_const_zero,sub_zero,add_zero] using hb

end
end Solution.FiniteLaw
