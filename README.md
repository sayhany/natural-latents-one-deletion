# Linear Growth of the One-Deletion Natural-Latent Constant (Lean 4)

A machine-checked Lean 4 proof resolving the dimension dependence of the stochastic-to-deterministic natural-latent constant under **single-coordinate deletion** ($m = 1$).

Every definition of substance is imported unmodified from Satya Benson's [`satchlj/general_stoch_to_det`](https://github.com/satchlj/general_stoch_to_det) (pinned at commit `a82d50c`).

## Main Results (Kernel-Verified in Lean 4)

For a finite joint law $p$ on $n \ge 2$ variables $X = (X_1, \dots, X_n)$:
- **Stochastic optimum:** $\tau(p) = \inf_Y \bigl[\operatorname{TC}(X \mid Y) + \max_{1 \le i \le n} I(Y; X_i \mid X_{-i})\bigr]$
- **Deterministic optimum:** $T(p) = \min_{Z = \Gamma(X)} \bigl[\operatorname{TC}(X \mid Z) + \max_{1 \le i \le n} H(Z \mid X_{-i})\bigr]$

Let $C(n)$ denote the tightest alphabet-size-independent factor such that $T(p) \le C(n)\,\tau(p)$ for all finite laws $p$ on $n$ variables. Prior upstream work proved $C(n) = O(n^5)$ (`~388 n^5`) for $n \ge 3$ and left open whether any growth with $n$ is real.

This repository proves:

1. **Exact linear growth ($\Theta(n)$) for all $n \ge 2$:**
   $$\frac{3}{10}\,n < C(n) \le 21.5\,n - 0.8.$$
   In particular, `A2Challenge.Unbounded` holds (`¬ DimensionFree`), and the greatest admissible growth exponent is **exactly $1$** (`Solution.optimal_exponent`).
2. **Arbitrary absolute gap (`Solution.arbitrary_gap`, `Solution.binary_gap`):**
   For every $c > 0$ and every $\varepsilon > 0$, there exists a binary law $p$ (on sufficiently many variables) with
   $$\tau(p) < \varepsilon, \qquad T(p) > \frac{1}{7}\text{ bit}, \qquad T(p) > c\,\tau(p).$$
   Thus, under single-coordinate deletion redundancy, arbitrarily small stochastic error does not imply small deterministic error independently of dimension.
3. **Certified small-dimension bounds and separation from $n = 2$:**

| Variables $n$ | Strict Lower Bound | Upper Bound | Lean Theorems |
|---:|---:|---:|---|
| 2 | $2.852$ (`713/250`) | $13.96$ (`349/25`) | `Solution.lower_2`, `Solution.upper_2` |
| 3 | $3.911$ (`3911/1000`) | $63.70$ (`637/10`) | `Solution.lower_3`, `Solution.upper_3` |
| 4 | $4.172$ (`1043/250`) | $85.08$ (`2127/25`) | `Solution.lower_4`, `Solution.upper_4` |
| 46 | $13.965$ (`2793/200`) | $987.651\dots$ (`232098/235`) | `Solution.lower_46`, `Solution.upper_46` |
| 64 | $19.395$ (`3879/200`) | $1374.637\dots$ (`446757/325`) | `Solution.lower_64`, `Solution.upper_64` |

Since $C(2) \le 13.96 < 13.965 < C(46)$, every $n \ge 46$ separates strictly from $n = 2$ (`Solution.beyond_two`).

## Every positive deletion budget

For every $n\ge2$ and $1\le m\le n$, [`Solution.all_budget_lower`](Solution/Field/AllBudgets.lean) gives a binary law with $T_m(p)>\frac{3n}{49m}\tau_m(p)$. In particular,

$$
\frac{3}{49}\frac{n}{m}<C(n,m).
$$

[`Solution.all_budget_unbounded_of_vanishing_ratio`](Solution/Field/AllBudgets.lean) rules out a uniform factor whenever $\inf_{n\ge2}m(n)/n=0$. Together with the [companion upper bound](https://github.com/sayhany/natural-latents-half-deletion/blob/b9648c5983d86e050c2c930c65753a6e473e6ce0/Solution/Coupling/Price.lean), this gives $C(n,m)=\Theta(n/m)$ uniformly over the full budget range. See the [short proof](Solution/Proof.md#every-positive-deletion-budget).

## Companion Repositories

- **Half deletion ($m = \lfloor n/2 \rfloor$) and general budget $m$:** `natural-latents-half-deletion` proves the complementary **dimension-free** bound $2.76 < C(n, \lfloor n/2 \rfloor) \le 67.605$ and $C(n, m) \le 1 + 29.6019\,(n/m)$ for all $1 \le m \le n$.
- **Two variables ($n = 2$, sum redundancy):** `natural-latents-two-variable` proves $2.01582001 < C^* \le 5.447985627$ and seven structural theorems.

## Reading the Proof

- **[`Solution/Proof.md`](Solution/Proof.md):** Complete human-readable mathematical exposition of the lower bound (mean-field two-layer spin model, resampling bias budget, opposite-corner subcube pairing, Stein walk certificates, and small binary laws) and the upper bound (posterior replicas, $(3/2, 3/2)$-hypercontractivity prefix inequality, and dual-exponent shared exponential race).
- **[`Challenge/A2.lean.in`](Challenge/A2.lean.in):** Frozen challenge definitions importing `satchlj/general_stoch_to_det`.
- **[`Solution.lean`](Solution.lean):** Top-level theorem statements and exports.
- **[`Check/Verify.lean`](Check/Verify.lean):** Trusted syntactic type-match and axiom auditor.

## Verification

Lean checks the 12 claims in `answer.json` against the frozen statements using only `[propext, Classical.choice, Quot.sound]`. The static scan excludes `sorry`, `native_decide` and custom axioms.

```bash
# Quick check: trusted hashes, static scan, Lean build, statement match & axiom audit
scripts/check.sh --quick

# Full check: also replays all Solution modules in leanchecker
scripts/check.sh

# CI-grade check: replays every declaration including Mathlib & upstream deps in a fresh kernel
scripts/check.sh --fresh
```

The two additional budget theorems are exported by `Solution.lean` and included in the kernel replay. To audit their dependencies directly after the build, run

```bash
lake env lean --stdin <<'LEAN'
import Solution
#print axioms Solution.all_budget_lower
#print axioms Solution.all_budget_unbounded_of_vanishing_ratio
LEAN
```

`TRUSTED.sha256` pins all verification scripts, challenge definitions, `lakefile.toml`, `lake-manifest.json`, and the GitHub Actions workflow (`ci/check.yml` / `.github/workflows/check.yml`).

## AI Assistance & Provenance

This proof was developed using **AI-assisted theorem proving in Lean 4** (human problem design, frozen challenge harness, statement auditing, and direction; LLM-assisted proof search, Lean 4 formalization, and exposition drafting). Lean's kernel checks the proofs against the unmodified upstream definitions. The verification harness audits the frozen statements, and the additional declarations can be checked directly as shown above.

## License and Attribution

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)). See [`NOTICE`](NOTICE) for full upstream credits to David Lorell, Satya Benson, Jeremy Gillen, and Alexis Olson.
