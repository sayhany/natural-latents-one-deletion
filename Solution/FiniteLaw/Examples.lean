import Solution.FiniteLaw.Two
import Solution.FiniteLaw.Three
import Solution.FiniteLaw.Four
import Solution.FiniteLaw.Diluted

/-!
# Small binary witnesses

Each of the first three examples keeps its gap after appending zeros.
A fourth example reserves a large atom for a separate latent value.
It makes both costs small enough for a uniform absolute bound.
-/

namespace Solution.FiniteLaw
open stoch_to_det A2Challenge

variable {d m k : ℕ} {X : Words d (m+1)} {q : Fin k → Counts (m+1)} {M l u : ℕ}

lemma lower_of (h : Verified X q M l u) (j : ℕ) (hj : d ≤ j+2) {c : ℝ} (hc : 0 ≤ c)
    (hgap : c * (u/(M:ℝ)) < l/(M:ℝ)) : LowerAt j c := by
  obtain ⟨p,hp,hl,hu⟩ := witness _ _ h hj
  exact ⟨1,p,hp,(mul_le_mul_of_nonneg_left hu hc).trans_lt (hgap.trans_le hl)⟩

theorem two (j : ℕ) : LowerAt j (713 / 250) :=
  lower_of Two.verified j (by omega) (by norm_num) (by norm_num)

theorem three (j : ℕ) (hj : 1 ≤ j) : LowerAt j (3911 / 1000) :=
  lower_of Three.verified j (by omega) (by norm_num) (by norm_num)

theorem four (j : ℕ) (hj : 2 ≤ j) : LowerAt j (1043 / 250) :=
  lower_of Four.verified j (by omega) (by norm_num) (by norm_num)

lemma gap_of (h : Verified X q M l u) (j : ℕ) (hj : d ≤ j+2)
    (hl : 1/7 < l/(M:ℝ)) (hu : ((j:ℝ)+2) * (u/(M:ℝ)) < 101/200)
    (hgap : 3/10 * ((j:ℝ)+2) * (u/(M:ℝ)) < l/(M:ℝ)) :
    ∃ p : Law j 1, IsPMF p ∧ 3/10 * ((j:ℝ)+2) * tau p < T p ∧
      1/7 < T p ∧ ((j:ℝ)+2) * tau p < 101/200 := by
  obtain ⟨p,hp,ha,hb⟩ := witness _ _ h hj
  exact ⟨p,hp,(mul_le_mul_of_nonneg_left hb (by positivity)).trans_lt (hgap.trans_le ha),
    hl.trans_le ha,(mul_le_mul_of_nonneg_left hb (by positivity)).trans_lt hu⟩

theorem small_gap (j : ℕ) (hj : j ≤ 10) :
    ∃ p : Law j 1, IsPMF p ∧ 3/10 * ((j:ℝ)+2) * tau p < T p ∧
      1/7 < T p ∧ ((j:ℝ)+2) * tau p < 101/200 := by
  rcases le_or_gt j 2 with h|h
  · interval_cases j
    · apply gap_of Two.verified <;> norm_num
    · apply gap_of Three.verified <;> norm_num
    · apply gap_of Four.verified <;> norm_num
  have ht : (j:ℝ) ≤ 10 := by exact_mod_cast hj
  apply gap_of Diluted.verified j (by omega) (by norm_num) <;>
    push_cast <;> linarith only [ht]

end Solution.FiniteLaw
