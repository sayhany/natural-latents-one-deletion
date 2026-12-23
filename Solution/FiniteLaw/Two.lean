import Solution.FiniteLaw.Check

/-!
# A binary example on 2 variables

Each row is a word. The columns are joint masses in millionths with
the 2 latent values. Row zero is the anchor.
-/

namespace Solution.FiniteLaw.Two
open Signals

def X : Words 2 4 :=
  ![![0,0],
    ![0,1],
    ![1,0],
    ![1,1]]

def columns : Fin 2 → Counts 4 :=
  ![![2500,78514,285,418390],
    ![418961,78563,285,2502]]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
theorem verified : Verified X columns 1000000 488064 171121 := by
  constructor <;> decide +kernel

end Solution.FiniteLaw.Two
