import Solution.FiniteLaw.Check

/-!
# A binary example on 4 variables

Each row is a word. The columns are joint masses in millionths with
the 2 latent values. Row zero is the anchor.
-/

namespace Solution.FiniteLaw.Four
open Signals

def X : Words 4 9 :=
  ![![0,0,0,0],
    ![0,1,0,0],
    ![1,1,0,0],
    ![0,0,0,1],
    ![0,0,1,1],
    ![1,0,0,0],
    ![0,0,1,0],
    ![0,1,0,1],
    ![1,0,0,1]]

def columns : Fin 2 → Counts 9 :=
  ![![139492,3464,0,129181,99550,2,87879,557,1],
    ![159931,144862,122088,5857,0,105200,0,909,1027]]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
theorem verified : Verified X columns 1000000 410229 98319 := by
  constructor <;> decide +kernel

end Solution.FiniteLaw.Four
