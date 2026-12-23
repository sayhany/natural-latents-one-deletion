-- Adapted from AlexisOlson/natural-latents, commit f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c.
-- Copyright 2026 Alexis Olson. Apache-2.0. See LICENSE and NOTICE in this directory.
-- Modified for the pinned stoch_to_det and Mathlib, including imports and namespaces.
-- Selected lemmas from NaturalLatents/Upstream/{Seed,Entropy,Floor,DomFloorCore,ContactInformation}.lean.
-- Derived in part from DLorell/stoch_to_det, revision 7b41957da9500716102cba323b3a48af0f23751c.
import stoch_to_det.NVarAllDeletion
import stoch_to_det.Floor

namespace Solution.Olson
open stoch_to_det Finset

lemma apply_le_push {α γ : Type*} [Fintype α] [DecidableEq γ] {m : α → ℝ}
    (hm : IsFinMeas m) (f : α → γ) (a : α) : m a ≤ push f m (f a) := by
  unfold push
  exact Finset.single_le_sum (fun b _ => hm b) (by simp)

lemma sum_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPMF p) : ∑ i, p i = 1 := hp.total

lemma product_isPMF_dom {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → ℝ} {v : κ → ℝ} (hu : IsPMF u) (hv : IsPMF v) :
    IsPMF (fun z : ι × κ => u z.1 * v z.2) := by
  refine ⟨fun z => mul_nonneg (hu.nonneg z.1) (hv.nonneg z.2), ?_⟩
  simp only [mass, Fintype.sum_prod_type, ← Finset.mul_sum, sum_one hv,
    mul_one, sum_one hu]

lemma condMI_equiv_left_local
    {A Γ Γ' Δ K : Type*} [Fintype A] [Fintype Γ] [Fintype Γ'] [Fintype Δ]
    [Fintype K] [DecidableEq Γ] [DecidableEq Γ'] [DecidableEq Δ] [DecidableEq K]
    {m : A → ℝ} (hm : IsPMF m) (f : A → Γ) (e : Γ ≃ Γ') (g : A → Δ) (h : A → K) :
    condMI (fun a => e (f a)) g h m = condMI f g h m := by
  have hfh := Hvar_equiv hm (fun a => (f a, h a))
    (Equiv.prodCongr e (Equiv.refl K))
  have htrip := Hvar_equiv hm (fun a => (f a, g a, h a))
    (Equiv.prodCongr e (Equiv.refl (Δ × K)))
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply] at hfh htrip
  simp only [condMI, hfh, htrip]

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma mX_eq_sum (q : α × β → ℝ) (x : α) : mX q x = ∑ y, q (x, y) := by
  unfold mX push
  rw [show (Finset.univ.filter fun a : α × β => a.1 = x) =
      Finset.univ.image (fun y : β => (x, y)) by
    ext z
    simp [Prod.ext_iff, eq_comm]]
  rw [Finset.sum_image]
  intro y₁ _ y₂ _ h
  exact congrArg Prod.snd h

lemma mY_eq_sum (q : α × β → ℝ) (y : β) : mY q y = ∑ x, q (x, y) := by
  unfold mY push
  rw [show (Finset.univ.filter fun a : α × β => a.2 = y) =
      Finset.univ.image (fun x : α => (x, y)) by
    ext z
    simp [Prod.ext_iff, eq_comm]]
  rw [Finset.sum_image]
  intro x₁ _ x₂ _ h
  exact congrArg Prod.fst h

lemma mX_zero_of_support_eq {q r : α × β → ℝ}
    (hq : IsPMF q) (hs : support q = support r) {x : α}
    (hx : mX q x = 0) : mX r x = 0 := by
  rw [mX_eq_sum]
  apply Finset.sum_eq_zero
  intro y _
  have hqxy : q (x, y) = 0 :=
    le_antisymm (hx ▸ apply_le_push hq.nonneg Prod.fst (x, y)) (hq.nonneg _)
  have hnotr : (x, y) ∉ support r := by
    rw [← hs]
    simp [support, hqxy]
  simpa [support] using hnotr

lemma mX_zero_iff_of_support_eq {q r : α × β → ℝ}
    (hq : IsPMF q) (hr : IsPMF r) (hs : support q = support r) (x : α) :
    mX q x = 0 ↔ mX r x = 0 := by
  exact ⟨mX_zero_of_support_eq hq hs,
    mX_zero_of_support_eq hr hs.symm⟩

lemma mY_zero_of_support_eq {q r : α × β → ℝ}
    (hq : IsPMF q) (hs : support q = support r) {y : β}
    (hy : mY q y = 0) : mY r y = 0 := by
  rw [mY_eq_sum]
  apply Finset.sum_eq_zero
  intro x _
  have hqxy : q (x, y) = 0 :=
    le_antisymm (hy ▸ apply_le_push hq.nonneg Prod.snd (x, y)) (hq.nonneg _)
  have hnotr : (x, y) ∉ support r := by
    rw [← hs]
    simp [support, hqxy]
  simpa [support] using hnotr

lemma mY_zero_iff_of_support_eq {q r : α × β → ℝ}
    (hq : IsPMF q) (hr : IsPMF r) (hs : support q = support r) (y : β) :
    mY q y = 0 ↔ mY r y = 0 := by
  exact ⟨mY_zero_of_support_eq hq hs,
    mY_zero_of_support_eq hr hs.symm⟩

lemma mul_ratio_rpow_one_third_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hzero : b = 0 ↔ a = 0) :
    b * ((a / b) ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  by_cases hb0 : b = 0
  · simp [hb0, hzero.mp hb0]
  · have hcube : ((a / b) ^ ((1 : ℝ) / 3)) ^ 3 = a / b := by
      convert Real.rpow_inv_natCast_pow (div_nonneg ha hb)
        (by norm_num : (3 : ℕ) ≠ 0) using 1
      norm_num
    rw [hcube, mul_div_cancel₀ _ hb0]

private lemma ratio_rpow_two_thirds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a / b) ^ ((1 : ℝ) / 3)) ^ 2 = (a / b) ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ha hb)]
  norm_num

private lemma mul_ratio_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (t : ℝ) :
    b ^ t * (a / b) ^ t = a ^ t := by
  rw [← Real.mul_rpow hb.le (div_nonneg ha hb.le), mul_div_cancel₀ _ hb.ne']

lemma contact_ratio_eq {S : Finset (α × β)} {w q r : α × β → ℝ}
    (hq : IsContact S w q) (hr : IsContact S w r)
    (hqs : support q = S) (hrs : support r = S) :
    ∀ z, r z = q z *
      ((mX r z.1 / mX q z.1) ^ ((1 : ℝ) / 3)) ^ 2 *
      ((mY r z.2 / mY q z.2) ^ ((1 : ℝ) / 3)) ^ 2 := by
  intro z
  by_cases hz : z ∈ S
  · have hqne : q z ≠ 0 := by simpa [← hqs, support] using hz
    have hqpos : 0 < q z := lt_of_le_of_ne (hq.1.nonneg z) (Ne.symm hqne)
    have hqxpos : 0 < mX q z.1 :=
      lt_of_lt_of_le hqpos (apply_le_push hq.1.nonneg Prod.fst z)
    have hqypos : 0 < mY q z.2 :=
      lt_of_lt_of_le hqpos (apply_le_push hq.1.nonneg Prod.snd z)
    have hrx : 0 ≤ mX r z.1 := (isPMF_push hr.1).nonneg _
    have hry : 0 ≤ mY r z.2 := (isPMF_push hr.1).nonneg _
    rw [ratio_rpow_two_thirds hrx hqxpos.le,
      ratio_rpow_two_thirds hry hqypos.le]
    calc
      r z = w z * mX r z.1 ^ ((2 : ℝ) / 3) * mY r z.2 ^ ((2 : ℝ) / 3) :=
        hr.2.2 z hz
      _ = (w z * mX q z.1 ^ ((2 : ℝ) / 3) * mY q z.2 ^ ((2 : ℝ) / 3)) *
          (mX r z.1 / mX q z.1) ^ ((2 : ℝ) / 3) *
          (mY r z.2 / mY q z.2) ^ ((2 : ℝ) / 3) := by
        rw [← mul_ratio_rpow hrx hqxpos ((2 : ℝ) / 3),
          ← mul_ratio_rpow hry hqypos ((2 : ℝ) / 3)]
        ring
      _ = q z * (mX r z.1 / mX q z.1) ^ ((2 : ℝ) / 3) *
          (mY r z.2 / mY q z.2) ^ ((2 : ℝ) / 3) := by rw [← hq.2.2 z hz]
  · have hrzero : r z = 0 := by simpa [← hrs, support] using hz
    simp [hrzero, hq.2.1 z hz]

lemma secant_equations {S : Finset (α × β)} {w q r : α × β → ℝ}
    (hq : IsContact S w q) (hr : IsContact S w r)
    (hqs : support q = S) (hrs : support r = S) :
    (∀ x, (∑ y, q (x, y) *
        ((mY r y / mY q y) ^ ((1 : ℝ) / 3)) ^ 2) =
      mX q x * (mX r x / mX q x) ^ ((1 : ℝ) / 3)) ∧
    (∀ y, (∑ x, q (x, y) *
        ((mX r x / mX q x) ^ ((1 : ℝ) / 3)) ^ 2) =
      mY q y * (mY r y / mY q y) ^ ((1 : ℝ) / 3)) := by
  have hsqr : support q = support r := hqs.trans hrs.symm
  have hratio := contact_ratio_eq hq hr hqs hrs
  constructor
  · intro x
    by_cases hqx0 : mX q x = 0
    · rw [hqx0, zero_mul]
      apply Finset.sum_eq_zero
      intro y _
      have hqxy : q (x, y) = 0 :=
        le_antisymm (hqx0 ▸ apply_le_push hq.1.nonneg Prod.fst (x, y)) (hq.1.nonneg _)
      simp [hqxy]
    · have hqxpos : 0 < mX q x :=
        lt_of_le_of_ne ((isPMF_push hq.1).nonneg x) (Ne.symm hqx0)
      have hrx0iff := mX_zero_iff_of_support_eq hq.1 hr.1 hsqr x
      have hrxne : mX r x ≠ 0 := fun h => hqx0 (hrx0iff.mpr h)
      have hrxpos : 0 < mX r x :=
        lt_of_le_of_ne ((isPMF_push hr.1).nonneg x) (Ne.symm hrxne)
      let F : ℝ := (mX r x / mX q x) ^ ((1 : ℝ) / 3)
      have hFpos : 0 < F := Real.rpow_pos_of_pos (div_pos hrxpos hqxpos) _
      have hrow : mX r x = F ^ 2 * (∑ y, q (x, y) *
          ((mY r y / mY q y) ^ ((1 : ℝ) / 3)) ^ 2) := by
        rw [mX_eq_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [hratio (x, y)]
        dsimp [F]
        ring
      have hcube : mX q x * F ^ 3 = mX r x :=
        mul_ratio_rpow_one_third_cube hrxpos.le hqxpos.le hrx0iff
      apply mul_left_cancel₀ (pow_ne_zero 2 hFpos.ne')
      change F ^ 2 * _ = F ^ 2 * (mX q x * F)
      rw [← hrow, ← hcube]
      ring
  · intro y
    by_cases hqy0 : mY q y = 0
    · rw [hqy0, zero_mul]
      apply Finset.sum_eq_zero
      intro x _
      have hqxy : q (x, y) = 0 :=
        le_antisymm (hqy0 ▸ apply_le_push hq.1.nonneg Prod.snd (x, y)) (hq.1.nonneg _)
      simp [hqxy]
    · have hqypos : 0 < mY q y :=
        lt_of_le_of_ne ((isPMF_push hq.1).nonneg y) (Ne.symm hqy0)
      have hry0iff := mY_zero_iff_of_support_eq hq.1 hr.1 hsqr y
      have hryne : mY r y ≠ 0 := fun h => hqy0 (hry0iff.mpr h)
      have hrypos : 0 < mY r y :=
        lt_of_le_of_ne ((isPMF_push hr.1).nonneg y) (Ne.symm hryne)
      let G : ℝ := (mY r y / mY q y) ^ ((1 : ℝ) / 3)
      have hGpos : 0 < G := Real.rpow_pos_of_pos (div_pos hrypos hqypos) _
      have hcol : mY r y = G ^ 2 * (∑ x, q (x, y) *
          ((mX r x / mX q x) ^ ((1 : ℝ) / 3)) ^ 2) := by
        rw [mY_eq_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [hratio (x, y)]
        dsimp [G]
        ring
      have hcube : mY q y * G ^ 3 = mY r y :=
        mul_ratio_rpow_one_third_cube hrypos.le hqypos.le hry0iff
      apply mul_left_cancel₀ (pow_ne_zero 2 hGpos.ne')
      change G ^ 2 * _ = G ^ 2 * (mY q y * G)
      rw [← hcol, ← hcube]
      ring

private lemma joint_pos_marginals {q : α × β → ℝ} (hq : IsPMF q)
    {z : α × β} (hz : 0 < q z) :
    0 < mX q z.1 ∧ 0 < mY q z.2 := by
  have hxle : q z ≤ mX q z.1 := apply_le_push hq.nonneg Prod.fst z
  have hyle : q z ≤ mY q z.2 := apply_le_push hq.nonneg Prod.snd z
  exact ⟨hz.trans_le hxle, hz.trans_le hyle⟩

/-- The product of marginals dominates the joint support. -/
theorem joint_absCont_product {q : α × β → ℝ} (hq : IsPMF q) :
    AbsCont q (fun z => mX q z.1 * mY q z.2) := by
  intro z hz
  by_contra hqz
  have hp := joint_pos_marginals hq (lt_of_le_of_ne (hq.nonneg z) (Ne.symm hqz))
  exact (mul_ne_zero hp.1.ne' hp.2.ne') hz

/-- Nonnegativity of the natural mutual-information budget. -/
theorem Knat_nonneg {q : α × β → ℝ} (hq : IsPMF q) : 0 ≤ Knat q := by
  apply Finset.sum_nonneg
  intro z _
  have hm : 0 ≤ mX q z.1 * mY q z.2 :=
    mul_nonneg ((isPMF_push hq).nonneg _) ((isPMF_push hq).nonneg _)
  exact mul_nonneg hm (phi_nonneg (div_nonneg (hq.nonneg z) hm))

end Solution.Olson
