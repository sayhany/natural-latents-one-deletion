import Solution.Olson.Pricing

/-!
# The two-variable sum estimate

The strengthened connected estimate applies to the exact two-variable
definitions pinned by the challenge. Convert from nats to bits and reduce
to connected supports. The general compression argument uses the
intermediate seed bound directly.
-/

namespace Solution.Compress
open stoch_to_det
noncomputable section

theorem pair {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {p : α × β → ℝ} (hp : IsPMF p) : T p ≤ 349/50 * tau p := by
  apply reduce_to_connected (349/50) _ p hp
  intro q hq hconn
  exact Olson.bits_of_nats (Olson.T_le_of_connected hq hconn)

end
end Solution.Compress
