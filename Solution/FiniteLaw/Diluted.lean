import Solution.FiniteLaw.Check

/-!
# A binary example on 5 variables

Each row is a word. The columns are joint masses in millionths with
the 3 latent values. Row zero is the anchor.
-/

namespace Solution.FiniteLaw.Diluted
open Signals

def X : Words 5 6 :=
  ![![0,0,0,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0],
    ![1,1,0,0,0],
    ![1,1,1,0,0],
    ![0,0,0,1,1]]

def columns : Fin 3 → Counts 6 :=
  ![![100392,57644,41436,30825,139,0],
    ![0,1396,1,38336,69832,0],
    ![0,0,0,0,0,659999]]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
theorem verified : Verified X columns 1000000 151400 39500 := by
  constructor <;> decide +kernel

end Solution.FiniteLaw.Diluted
