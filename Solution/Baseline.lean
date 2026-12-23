import Challenge.A2
import Solution.Linear

/-!
# The replica estimate at fixed dimensions
-/

namespace Solution
open stoch_to_det A2Challenge

theorem upper_3 : A2Challenge.Upper_3 := by
  intro k p hp
  exact Replicas.upper_of_price (K := 637/10) (n := 3) hp
    (by norm_num) (by norm_num) (by norm_num)

theorem upper_4 : A2Challenge.Upper_4 := by
  intro k p hp
  exact Replicas.upper_of_price (K := 2127/25) (n := 4) hp
    (by norm_num) (by norm_num) (by norm_num)

theorem upper_46 : A2Challenge.Upper_46 := by
  intro k p hp
  exact Replicas.upper_of_price (K := 232098/235) (n := 46) hp
    (by norm_num) (by norm_num) (by norm_num)

theorem upper_64 : A2Challenge.Upper_64 := by
  intro k p hp
  exact Replicas.upper_of_price (K := 446757/325) (n := 64) hp
    (by norm_num) (by norm_num) (by norm_num)

end Solution
