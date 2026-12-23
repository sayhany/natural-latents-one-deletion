import Solution.Field.Mask
import Solution.Field.Bonus

/-!
# Cancellation on a uniform subcube

For a pair of opposite corners the sum of any two copies of the
same additive function is constant. The quadratic statistic retains
the square of the sum of the fair signs.
-/

namespace Solution.Field
open stoch_to_det Signals Finset Real
noncomputable section

variable {n : ℕ} {q : Fin n → Bit → ℝ}

def fixedSum (q : Fin n → Bit → ℝ) (m : Cube n) :=
  ∑ i ∈ (live m)ᶜ, spin (favored (q i))

def logs (q : Fin n → Bit → ℝ) (x : Cube n) := ∑ i, log (q i (x i))

def logPair (q : Fin n → Bit → ℝ) (m : Cube n) := ∑ i, if m i = 0 then
  2 * log (q i (favored (q i))) else log (q i 0) + log (q i 1)

lemma total_draw (q : Fin n → Bit → ℝ) (m u : Cube n) :
    totalSpin (draw q m u) = walk (live m) u + fixedSum q m := by
  rw [totalSpin, ← sum_add_sum_compl (live m)]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i hi => ?_
    simp [draw, selectBit, (mem_filter.mp hi).2]
  refine sum_congr rfl fun i hi => ?_
  have hz : m i = 0 := by simpa [live] using hi
  simp [draw, selectBit, hz]

lemma logs_draw (q : Fin n → Bit → ℝ) (m u : Cube n) :
    logs q (draw q m u) + logs q (draw q m (reversed u)) = logPair q m := by
  rw [logs, logs, ← sum_add_distrib, logPair]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : m i = 0
  · simp [draw,selectBit,hi,two_mul]
  simp only [draw,selectBit,hi,if_false,reversed]
  generalize u i = b
  fin_cases b <;> simp [opposite,add_comm]

lemma walk_reverse (S : Finset (Fin n)) (u : Cube n) : walk S (reversed u) = -walk S u := by
  simp only [walk,reversed,spin_opposite,sum_neg_distrib]

lemma fair_reverse (f : Cube n → ℝ) :
    ∑ u, fair n u * f (reversed u) = ∑ u, fair n u * f u := by
  have h : Function.Involutive (reversed (n := n)) := by
    intro u
    funext i
    exact opposite_twice _
  exact Equiv.sum_comp (h.toPerm _) (fun u => fair n u * f u)

def phase (q : Fin n → Bit → ℝ) (c : ℝ) (x : Cube n) :=
  c - logs q x + 7/20 * (n:ℝ)⁻¹ * totalSpin x ^ 2

def offset (q : Fin n → Bit → ℝ) (c : ℝ) (m : Cube n) :=
  c - logPair q m / 2 + 7/20 * (n:ℝ)⁻¹ * fixedSum q m ^ 2 - 1/1000000

lemma cancel (q : Fin n → Bit → ℝ) (c : ℝ) (m u : Cube n) :
    (phase q c (draw q m u) + phase q c (draw q m (reversed u))) / 2 =
      offset q c m + 7/20 * (n:ℝ)⁻¹ * walk (live m) u ^ 2 + 1/1000000 := by
  rw [phase,phase,offset,total_draw,total_draw,walk_reverse,← logs_draw q m u]
  ring

def pairedCost (q : Fin n → Bit → ℝ) (r : Cube n → ℝ) (x : Cube n) :=
  cost (r x) (tensor q x)

lemma subcube_average {r : Cube n → ℝ} {c : ℝ}
    (he : ∀ x, r x ≠ 0 → |center (r x) (tensor q x) - phase q c x| ≤ 1/1000000)
    (m : Cube n) :
    fairMean (live m) (fun x => curve (offset q c m) (7/20*(n:ℝ)⁻¹*x^2)) - 1/1000000 ≤
      ∑ u, fair n u * pairedCost q r (draw q m u) := by
  let f (u : Cube n) := pairedCost q r (draw q m u)
  have hx (u : Cube n) : curve (offset q c m) (7/20*(n:ℝ)⁻¹ * walk (live m) u ^ 2) -
      1/1000000 ≤ (f u + f (reversed u))/2 := by
    apply opposite_bound (by positivity)
    intro ha hb
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp (he _ ha)
    obtain ⟨hb₁,hb₂⟩ := abs_le.mp (he _ hb)
    constructor <;> linarith only [ha₁,ha₂,hb₁,hb₂,cancel q c m u]
  have hs := sum_le_sum (s := univ) fun u _ =>
    mul_le_mul_of_nonneg_left (hx u) ((fair_pmf n).nonneg u)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass_one (fair_pmf _),one_mul, ← mul_div_assoc,
    mul_add, ← sum_div, sum_add_distrib,fair_reverse] at hs
  unfold fairMean
  unfold f at hs
  linarith only [hs]

def slope (q : Fin n → Bit → ℝ) (m : Cube n) (i : Fin n) :=
  7/10*(n:ℝ)⁻¹*fixedSum q m - (log (q i 0) - log (q i 1))/2

lemma logs_split (q : Fin n → Bit → ℝ) (m u : Cube n) :
    logs q (draw q m u) = logPair q m / 2 +
      ∑ i ∈ live m, ((log (q i 0)-log (q i 1))/2) * spin (u i) := by
  rw [logs,logPair,live,sum_filter,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : m i = 0
  · simp [draw,selectBit,hi]
  simp [draw,selectBit,hi]
  generalize u i = b
  fin_cases b <;> norm_num [spin] <;> ring

lemma phase_split (q : Fin n → Bit → ℝ) (c : ℝ) (m u : Cube n) :
    phase q c (draw q m u) = offset q c m + 7/20*(n:ℝ)⁻¹*walk (live m) u ^ 2 +
      form (slope q m) (live m) u + 1/1000000 := by
  rw [phase,offset,total_draw,logs_split]
  simp only [form,slope,sub_mul,sum_sub_distrib,← mul_sum,walk]
  ring

lemma bonus_average {r : Cube n → ℝ} {c : ℝ}
    (he : ∀ x, r x ≠ 0 → |center (r x) (tensor q x) - phase q c x| ≤ 1/1000000)
    (m : Cube n) {j : Regime} {B : ℝ → ℝ} {z f₀ : ℝ}
    (hx : ∀ {s v a b p w : ℝ}, 0 ≤ s →
      (a ≠ 0 → offset q c m+s+v ≤ center a b ∧ center a b ≤ offset q c m+s+v+2/1000000) →
      (p ≠ 0 → offset q c m+s-v ≤ center p w ∧ center p w ≤ offset q c m+s-v+2/1000000) →
      base j f₀ (offset q c m) s + B v - 1/1000000 ≤ (cost a b + cost p w)/2)
    (hz : z ≤ ∑ u, fair n u * B (form (slope q m) (live m) u)) :
    fairMean (live m) (fun x => base j f₀ (offset q c m) (7/20*(n:ℝ)⁻¹*x^2)) + z - 1/1000000 ≤
      ∑ u, fair n u * pairedCost q r (draw q m u) := by
  let f (u : Cube n) := pairedCost q r (draw q m u)
  have hl (u : Cube n) : base j f₀ (offset q c m) (7/20*(n:ℝ)⁻¹ * walk (live m) u ^ 2) +
      B (form (slope q m) (live m) u) - 1/1000000 ≤ (f u + f (reversed u))/2 := by
    apply hx (by positivity)
    · intro ha
      obtain ⟨ha₁,ha₂⟩ := abs_le.mp (he _ ha)
      constructor <;> linarith only [ha₁,ha₂,phase_split q c m u]
    intro ha
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp (he _ ha)
    have ht := phase_split q c m (reversed u)
    rw [walk_reverse,neg_sq,form_reverse] at ht
    constructor <;> linarith only [ha₁,ha₂,ht]
  have hs := sum_le_sum (s := univ) fun u _ =>
    mul_le_mul_of_nonneg_left (hl u) ((fair_pmf n).nonneg u)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass_one (fair_pmf _),one_mul, ← mul_div_assoc,
    mul_add, ← sum_div, sum_add_distrib,fair_reverse] at hs
  unfold fairMean
  unfold f at hs
  linarith only [hz,hs]

end
end Solution.Field
