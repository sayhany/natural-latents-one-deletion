import Solution.Scores
import Challenge.A2

/-!
# Binary logarithms by repeated squaring

Each step removes an integral power of two. Round the remaining
integer quotient either down or up. The input to a score is a ratio
of two counts, so both counts can first be scaled by a common power
of two for precision.
-/

namespace Solution.FiniteLaw
open stoch_to_det Finset Real

def choosePower (x a : ℕ) := if 2^(a+1) ≤ x then a+1 else a

def tick (upper : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x.log2 + upper.toNat
  | k+1, x, a =>
    let b := choosePower x a
    2^k * b + tick upper k (x*x / 2^b + upper.toNat) b

lemma choosePower_le {x a : ℕ} (h : 2^a ≤ x) : 2^choosePower x a ≤ x := by
  unfold choosePower
  split <;> assumption

lemma log_product {m : ℕ} (hm : 0 < m) (a : ℕ) :
    log ((m:ℝ)*2^a) = log (m:ℝ) + a * log 2 := by
  rw [log_mul (by positivity) (by positivity),log_pow]

theorem tick_bounds (k x a : ℕ) (ha : 2^a ≤ x) :
    tick false k x a * log 2 ≤ (2:ℝ)^k * log x ∧
      (2:ℝ)^k * log x ≤ tick true k x a * log 2 := by
  induction k generalizing x a with
  | zero =>
    have hx : 0 < x := lt_of_lt_of_le (by positivity) ha
    have h₀ : (2:ℝ)^x.log2 ≤ x := by exact_mod_cast Nat.log2_self_le hx.ne'
    have h₁ : (x:ℝ) < (2:ℝ)^(x.log2+1) := by exact_mod_cast Nat.lt_log2_self
    have hu := log_le_log (by positivity) h₁.le
    have hl := log_le_log (by positivity) h₀
    rw [log_pow] at hl hu
    simpa only [tick,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,pow_zero,one_mul]
      using And.intro hl hu
  | succ k ih =>
    let b := choosePower x a
    let q := 2^b
    let y := x*x/q
    have hq : 0 < q := by unfold q; positivity
    have hqx : q ≤ x := choosePower_le ha
    have hx := hq.trans_le hqx
    have hyq : q ≤ y := (Nat.le_div_iff_mul_le hq).mpr (Nat.mul_le_mul hqx hqx)
    have hy := hq.trans_le hyq
    have hb : (y:ℝ)*2^b ≤ (x:ℝ)^2 := by
      rw [sq]
      exact_mod_cast Nat.div_mul_le_self (x*x) q
    have he : (x:ℝ)^2 < ((y+1:ℕ):ℝ)*2^b := by
      rw [sq]
      exact_mod_cast (Nat.div_lt_iff_lt_mul hq).mp (show x*x/q < y+1 from Nat.lt_succ_self _)
    have hl := log_le_log (by positivity) hb
    have hu := log_le_log (by positivity) he.le
    rw [log_pow,log_product hy] at hl
    rw [log_pow,log_product (Nat.succ_pos y)] at hu
    norm_num only [Nat.cast_ofNat] at hl hu
    simp only [tick,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    constructor
    · linarith only [(ih y b hyq).1,mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 2^k by positivity)]
    · linarith only [(ih (y+1) b (hyq.trans (Nat.le_succ y))).2,
        mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2^k by positivity)]

/-- Case analysis on the count lets repeated fibers reuse the same computation. -/
def logTick (upper : Bool) : ℕ → ℤ
  | 0 => 0
  | n+1 => tick upper 22 ((n+1)*2^30) ((n+1).log2+30)

lemma logTick_eq (upper : Bool) {x : ℕ} (hx : 0 < x) :
    logTick upper x = (tick upper 22 (x*2^30) (x.log2+30) : ℤ) := by
  cases x
  · omega
  rfl

lemma tick_ratio {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    ((logTick false x - logTick true y : ℤ) : ℝ) ≤ 4194304 * lg (x / (y:ℝ)) ∧
      4194304 * lg (x / (y:ℝ)) ≤ ((logTick true x - logTick false y : ℤ) : ℝ) := by
  have ha := tick_bounds 22 (x*2^30) (x.log2+30)
    (by rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le hx.ne'))
  have hb := tick_bounds 22 (y*2^30) (y.log2+30)
    (by rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le hy.ne'))
  rw [lg_eq_log_div,log_div (by positivity) (by positivity),← mul_div_assoc,
    le_div_iff₀ (log_pos one_lt_two),div_le_iff₀ (log_pos one_lt_two)]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_mul (show (x:ℝ) ≠ 0 by positivity) (show (2:ℝ)^30 ≠ 0 by positivity),
    log_mul (show (y:ℝ) ≠ 0 by positivity) (show (2:ℝ)^30 ≠ 0 by positivity)] at ha hb
  simp only [logTick_eq _ hx,logTick_eq _ hy,Int.cast_sub,Int.cast_natCast]
  constructor <;> linarith only [ha,hb]

end Solution.FiniteLaw
