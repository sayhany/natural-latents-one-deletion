import Solution.Field.Stein.Tail
import Solution.Field.Stein.Active

/-!
# A transition at the edge of a central interval

The difference operator samples the two neighboring edge midpoints.
If the inner test lies below the outer one at a positive crossing,
both estimates survive the transition. The lemma is used twice.
-/

namespace Solution.Field.Stein
open stoch_to_det Signals Finset Real
noncomputable section

def Reflects (F : ℝ → ℝ) := ∀ s, F (-s) = -F s

def Ordered (b : ℤ) (F G : ℝ → ℝ) :=
  ∀ s : ℝ, 0 ≤ s → 10*s^2 < (b:ℝ)+22 → F s ≤ G s

variable {P : ℝ → Prop} {F G : ℝ → ℝ} {h y : ℝ} {b : ℤ}

open Classical in
def splice (P : ℝ → Prop) (F G : ℝ → ℝ) (s : ℝ) :=
  if P s then F s else G s

lemma splice_neg (hp : Central P b) (hf : Reflects F) (hg : Reflects G) :
    Reflects (splice P F G) := by
  intro s
  have he : P (-s) ↔ P s := ⟨hp.back (by rw [neg_sq]),hp.back (by rw [neg_sq])⟩
  by_cases ha : P s
  · rw [splice,splice,if_pos (he.mpr ha),if_pos ha,hf]
  rw [splice,splice,if_neg (mt he.mp ha),if_neg ha,hg]

lemma diff_abs (hf : Reflects F) (h y : ℝ) : diff h F |y| = diff h F y := by
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy]
  rw [abs_of_nonpos hy,diff,diff,show -y+h=-(y-h) by ring,show -y-h=-(y+h) by ring,
    hf,hf]
  ring

lemma join_active (hp : Central P b) (hj : Ordered b F G) (hh : 0 < h)
    (hh' : h^2 ≤ 1/7) (hy : 0 ≤ y) (hs : h*y ≤ 1) (ha : P y) :
    diff h F y ≤ diff h (splice P F G) y := by
  have hl : P (y-h) := by
    rcases le_total h y with hl|hl
    · exact hp.back (by nlinarith only [sq_nonneg h,mul_le_mul_of_nonneg_left hl hh.le]) ha
    exact hp.center (by nlinarith only [hh',mul_le_mul_of_nonneg_left hl hy,mul_nonneg hy hh.le])
  have hr : F (y+h) ≤ splice P F G (y+h) := by
    unfold splice
    split
    · exact le_rfl
    exact hj _ (add_nonneg hy hh.le) (by nlinarith only [hp.width ha,hh',hs])
  rw [diff,diff,show splice P F G (y-h) = F (y-h) by simp [splice,hl]]
  gcongr

lemma join_inactive (hp : Central P b) (hj : Ordered b F G) (hh : 0 < h)
    (hh' : h^2 ≤ 1/7) (hy : 0 ≤ y) (ha : ¬ P y) :
    diff h G y ≤ diff h (splice P F G) y := by
  have hy' : 1 < y^2 := lt_of_not_ge (ha ∘ hp.center)
  have hl : ¬ P (y+h) := fun he => ha (hp.back (by nlinarith) he)
  have hr : splice P F G (y-h) ≤ G (y-h) := by
    unfold splice
    split
    next he => exact hj _ (by nlinarith) (by linarith only [hp.width he])
    exact le_rfl
  rw [diff,diff,show splice P F G (y+h) = G (y+h) by simp [splice,hl]]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hr (by positivity)) _) (by positivity)

lemma ordered_splice {H : ℝ → ℝ} {b' : ℤ} (h₁ : Ordered b F G) (h₂ : Ordered b' G H)
    (hb : b ≤ b') (Q : ℝ → Prop) : Ordered b F (splice Q G H) := by
  intro s hs hs'
  have he := h₁ s hs hs'
  rw [splice]
  split
  · exact he
  exact he.trans (h₂ s hs (hs'.trans_le (by exact add_le_add_left (by exact_mod_cast hb) _)))

lemma reflects_blend {a : ℝ} (hf : Reflects F) (hg : Reflects G) :
    Reflects (fun y => (1-a)*F y+a*G y) := by
  intro s
  simp only [hf s,hg s]
  ring

lemma ordered_blend {F' G' : ℝ → ℝ} {a : ℝ} (hf : Ordered b F G) (hg : Ordered b F' G')
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Ordered b (fun y => (1-a)*F y+a*F' y) (fun y => (1-a)*G y+a*G' y) :=
  fun s hs hs' => add_le_add (mul_le_mul_of_nonneg_left (hf s hs hs') (sub_nonneg.mpr ha'))
    (mul_le_mul_of_nonneg_left (hg s hs hs') ha)

end
end Solution.Field.Stein
