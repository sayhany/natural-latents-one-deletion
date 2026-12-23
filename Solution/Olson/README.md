# Sum of two recovery costs

These files adapt the proof of Alexis Olson’s [natural-latents](https://github.com/AlexisOlson/natural-latents/tree/f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c) at revision `f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c`, under [Apache 2.0](LICENSE). The original [NOTICE](NOTICE) gives the provenance, including earlier work of David Lorell, Satya Benson and Jeremy Gillen.

The original proof gives a factor of $13999/2000$ for **the sum** of the two conditional recovery costs on an arbitrary finite pair. The variant here gives $349/50$. The comparison with a maximum and the applications to $n$ variables are outside this directory.

The modules from `NaturalLatents/General/` use the namespace `Solution.Olson` and the definitions of `stoch_to_det` in the challenge’s pinned dependency. [Support](Support.lean), [Clock](Clock.lean) and [Coordinate](Coordinate.lean) supply selected helper results from `NaturalLatents/Upstream/` missing from the public interface of that dependency. Further changes accommodate Lean 4.33.0-rc2 and its version of Mathlib. The reduction to connected supports uses the pinned theorem directly.

The revised [scalar certificates](PairCharge/Certificate.lean) change the linear correction slope, use a cubic lower bound on the price, and verify three quintic inequalities. [PairCharge](PairCharge.lean) applies these certificates with $\beta=9/100$ and $\gamma=187/1600$. [Pricing](Pricing.lean) combines the estimates for a connected support at a new race exponent $2341/500$. The author’s [proof overview](https://github.com/AlexisOlson/natural-latents/blob/f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c/docs/overview.md) explains the estimates and links to their mathematical proofs.

For use in the many-variable proof, [RaceTransport](RaceTransport.lean) now allows separate exponents for the two conditional entropies of one calibrated family. [ExponentialRace](ExponentialRace.lean) recovers the original estimate by specializing to equal exponents. [Pricing](Pricing.lean) also exposes the mismatch payment independently of this choice.
