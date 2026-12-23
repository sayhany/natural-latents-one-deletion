import Solution.FiniteLaw.Check

/-!
# A binary example on 3 variables

Each row is a word. The columns are joint masses in millionths with
the 2 latent values. Row zero is the anchor.
-/

namespace Solution.FiniteLaw.Three
open Signals

def X : Words 3 8 :=
  ![![0,1,0],
    ![1,0,1],
    ![0,0,1],
    ![0,1,1],
    ![0,0,0],
    ![1,1,1],
    ![1,1,0],
    ![1,0,0]]

def columns : Fin 2 → Counts 8 :=
  ![![2,216388,105480,6530,21,1501,1,3],
    ![291448,2726,85798,179457,107723,705,1886,331]]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
theorem verified : Verified X columns 1000000 444553 113660 := by
  constructor <;> decide +kernel

end Solution.FiniteLaw.Three
