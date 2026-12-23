# Goal

Decide whether the stochastic-to-deterministic natural-latent constant depends on the number of
variables, and prove the answer in Lean.

For a finite law `p` on `n` variables, `τ(p)` is the best score of a stochastic natural latent and
`T(p)` the best score of a deterministic one, with one deleted coordinate. Upstream proves
`T ≤ C(n) · τ` with `C(n)` a polynomial in `n`. The definitions are in `Challenge/A2.lean.in`. Read
them there; that file is the only statement that counts.

Exactly one of these is true. Prove it.

- `A2Challenge.Unbounded`: no constant works for every `n`.
- `A2Challenge.DimensionFree`: one constant works for every `n`.

## Done

`scripts/check.sh` prints `PASS` with `status: RESOLVED`, and the `check` workflow is green on a
pull request that carries the proof.

## Progress that counts before that

Each item is a claim in `answer.json` with a kernel-checked theorem behind it. In order of value:

1. `growth`: `C(n) > coeff · n ^ expo` for every `n ≥ 2`. A larger exponent is better.
2. A `lower` bound for some `n` at or above the best `upper` bound for a smaller `n`. The checker
   then reports that the constant grows between those two sizes.
3. Any larger `lower[n]` or smaller `upper[n]`.

After `RESOLVED (unbounded)`, keep working on item 1. The gap between the proved growth exponent
and upstream's polynomial is then the open quantity.

`scripts/answer.py` documents the claim format and the theorem name each claim needs.

## Boundaries

- Change only `Solution.lean`, `Solution/`, `answer.json` and `lab/`.
- The only axioms allowed are `propext`, `Classical.choice` and `Quot.sound`.
- Numerical evidence, a special case, a changed definition and a weaker statement are not results.
  Report only what `scripts/check.sh` verifies.
- If you believe a definition in `Challenge/A2.lean.in` misstates the mathematics, do not work
  around it. Write the issue up in `Solution/NOTES.md` and say so.

## Verify

Run `scripts/check.sh --quick` while iterating and `scripts/check.sh` before reporting. The `check`
workflow reruns everything from a clean checkout with the checker taken from `main`, so a local
`PASS` is not yet a result. `lab/` holds a fast numerical search for hard laws; `lab/README.md`
explains it.

If one target is blocked, finish what you can and state exactly what is proved, what is not, and
why.
