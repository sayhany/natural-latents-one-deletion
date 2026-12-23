import Solution.Field.Stein.Reference

/-!
# Walk certificates at the lower interpolation endpoints, part 2

The rows p and q give the central polynomial, and x and y give
the middle polynomial when needed. The grid v represents the
target, o the outer surplus, a and b the central penalty on
its two intervals, and f the available supporting lines.
-/

namespace Solution.Field.Stein.Cert
noncomputable section

open CheckPoly

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

namespace LowerHeavy

def p : Row := mulR 3327863685120000000000000000000000000000000000000000000
  [(-15055,190749,-106007),
   (10920,63922,-78613),
   (5270,-21866,39505),
   (-1196,6447,-17645),
   (43,-795,1241)]

def q : Row := []

def x : Row := mulR 3327863685120000000000000000000000000000000000000000000
  [(119783,720370,-597117),
   (-51866,-225074,157211),
   (12239,28180,-14115),
   (-783,-1320,252)]

def y : Row := []

def v : Grid := scale 1446897254400000000000000000000000000000000000000000000
  [[(80881,0,0)],[(-121440,0,0)]]

def o : Grid := scale 361724313600000000000000000000000000000000000000000000
  [[(8360701,0,0)],[(485760,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .heavy) (3/4) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .heavy) (3/4) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 110395478016000000000000000000000000000000000000000000
  [(246016,-2126848,4596736),
   (-437472,1891008,0),
   (194481,0,0)]

def b : Row := mulR 110395478016000000000000000000000000000000000000000000
  [(3025,-235840,4596736)]

def f : Side → Row
  | .flat => mulR 1477363484712960000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 5546439475200000000000000000000000000000000000000000000
      [(145578,102000,-68000),
       (26775,0,0)]
  | .second => mulR 5546439475200000000000000000000000000000000000000000000
      [(-15276,210000,-140000),
       (55125,0,0)]
  | .third => mulR 11092878950400000000000000000000000000000000000000000000
      [(-128058,174000,-116000),
       (45675,0,0)]
  | .fourth => mulR 465900915916800000000000000000000000000000000000000000000
      [(-6727,6000,-4000),
       (1575,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .heavy) r (7/20*(3/4)*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .heavy) r (7/20*(3/4)) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .heavy) i r (7/20*(3/4)*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .heavy) p q gB2 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .heavy) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .heavy) p q x y [32,40] := by decide +kernel
lemma tail_ok : tailOK (.part .heavy) (cuts (.part .heavy)).edge x y o [52,63] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .heavy) r) (hh : 0 < h)
    (hd : (divisor (.part .heavy):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .heavy) (3/4) (24/25) r h F G H :=
  certified gain_B2 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end LowerHeavy

namespace LowerLarge

def p : Row := mulR 3327863685120000000000000000000000000000000000000000000
  [(-17328,169912,-42582),
   (10573,55136,-41549),
   (3713,-12582,22437),
   (-844,3411,-13116),
   (7,-573,1144)]

def q : Row := []

def x : Row := mulR 3327863685120000000000000000000000000000000000000000000
  [(154647,672773,-1010433),
   (-69502,-183896,380528),
   (13306,18725,-52376),
   (-729,-713,2493)]

def y : Row := []

def v : Grid := scale 1957566873600000000000000000000000000000000000000000000
  [[(48049,0,0)],[(-89760,0,0)]]

def o : Grid := scale 1957566873600000000000000000000000000000000000000000000
  [[(1521901,0,0)],[(89760,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .large) (3/4) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .large) (3/4) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 72414313788211200000000000000000000000000000000000000
  [(443556,-4162500,9765625),
   (-699300,3281250,0),
   (275625,0,0)]

def b : Row := mulR 72414313788211200000000000000000000000000000000000000
  [(19881,-881250,9765625)]

def f : Side → Row
  | .flat => mulR 1409350270648320000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 5546439475200000000000000000000000000000000000000000000
      [(119826,102000,-68000),
       (26775,0,0)]
  | .second => mulR 38825076326400000000000000000000000000000000000000000000
      [(-8064,30000,-20000),
       (7875,0,0)]
  | .third => mulR 11092878950400000000000000000000000000000000000000000000
      [(-159216,174000,-116000),
       (45675,0,0)]
  | .fourth => mulR 33278636851200000000000000000000000000000000000000000000
      [(-108821,84000,-56000),
       (22050,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .large) r (7/20*(3/4)*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .large) r (7/20*(3/4)) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .large) i r (7/20*(3/4)*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .large) p q gB2 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .large) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .large) p q x y [32,40] := by decide +kernel
lemma tail_ok : tailOK (.part .large) (cuts (.part .large)).edge x y o [52,63] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .large) r) (hh : 0 < h)
    (hd : (divisor (.part .large):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .large) (3/4) (24/25) r h F G H :=
  certified gain_B2 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end LowerLarge

namespace LowerLast

def p : Row := mulR 3327863685120000000000000000000000000000000000000000000
  [(-19052,177686,-100837),
   (10979,45009,-52591),
   (2905,-4086,-20501),
   (-641,345,3962),
   (-17,-234,-1017)]

def q : Row := []

def x : Row := mulR 3327863685120000000000000000000000000000000000000000000
  [(75224,449798,-57044),
   (-24191,-34874,-273723),
   (4171,-10086,79564),
   (-191,1005,-6340)]

def y : Row := []

def v : Grid := scale 1446897254400000000000000000000000000000000000000000000
  [[(55531,0,0)],[(-121440,0,0)]]

def o : Grid := scale 723448627200000000000000000000000000000000000000000000
  [[(4084253,0,0)],[(242880,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .last) (3/4) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .last) (3/4) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 1800961523712000000000000000000000000000000000000000
  [(21650409,-162855000,306250000),
   (-24428250,91875000,0),
   (6890625,0,0)]

def b : Row := mulR 28815384379392000000000000000000000000000000000000000
  [(257049,-4436250,19140625)]

def f : Side → Row
  | .flat => mulR 1371163034861568000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 5546439475200000000000000000000000000000000000000000000
      [(99978,102000,-68000),
       (26775,0,0)]
  | .second => mulR 38825076326400000000000000000000000000000000000000000000
      [(-13122,30000,-20000),
       (7875,0,0)]
  | .third => mulR 277321973760000000000000000000000000000000000000000000000
      [(-7515,6960,-4640),
       (1827,0,0)]
  | .fourth => mulR 33278636851200000000000000000000000000000000000000000000
      [(-122873,84000,-56000),
       (22050,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .last) r (7/20*(3/4)*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .last) r (7/20*(3/4)) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .last) i r (7/20*(3/4)*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .last) p q gB2 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .last) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .last) p q x y [32,40] := by decide +kernel
lemma tail_ok : tailOK (.part .last) (cuts (.part .last)).edge x y o [52,63] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .last) r) (hh : 0 < h)
    (hd : (divisor (.part .last):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .last) (3/4) (24/25) r h F G H :=
  certified gain_B2 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end LowerLast

namespace LowerWide

def p : Row := mulR 33278636851200000000000000000000000000000000000000000000
  [(-2269,19820,-26077),
   (1696,2941,-6732),
   (203,1033,-2024),
   (-47,-336,-195)]

def q : Row := []

def v : Grid := scale 133114547404800000000000000000000000000000000000000000000
  [[(671,-1742,0)],[(-1320,0,0)]]

def o : Grid := scale 33278636851200000000000000000000000000000000000000000000
  [[(39477,-13936,0)],[(5280,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target .wide (3/4) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus .wide (3/4) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature]
  <;> ring

lemma center_ok : centerOK .wide p q gB2 [] [] v [32] := by decide +kernel
lemma tail_ok : tailOK .wide (height .wide) p q o [29,35,41,50] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window .wide r) (hh : 0 < h)
    (hd : (divisor .wide:ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier .wide (3/4) (24/25) r h F G H :=
  flat_certified gain_B2 target_eq surplus_eq (fun _ _ => rfl) (fun _ _ _ => rfl)
    center_ok tail_ok hr hh hd

end LowerWide

namespace LowerLow

def p : Row := mulR 33278636851200000000000000000000000000000000000000000000
  [(1445,44633,33815),
   (1318,-1347,-13644),
   (74,547,2293),
   (-30,-138,-160)]

def q : Row := []

def v : Grid := scale 33278636851200000000000000000000000000000000000000000000
  [[(5297,0,0)],[(-5280,0,0)]]

def o : Grid := scale 99835910553600000000000000000000000000000000000000000000
  [[(14901,0,0)],[(1760,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target .low (3/4) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus .low (3/4) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature]
  <;> ring

lemma center_ok : centerOK .low p q gB2 [] [] v [32] := by decide +kernel
lemma tail_ok : tailOK .low (height .low) p q o [29,35,41,50] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window .low r) (hh : 0 < h)
    (hd : (divisor .low:ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier .low (3/4) (24/25) r h F G H :=
  flat_certified gain_B2 target_eq surplus_eq (fun _ _ => rfl) (fun _ _ _ => rfl)
    center_ok tail_ok hr hh hd

end LowerLow

namespace LowerPlain

def p : Row := mulR 332786368512000000000000000000000000000000000000000
  [(-240116552,-24992431,2219034314),
   (-66374727,765321871,-1196699396),
   (21221734,-227104197,391476984),
   (-3619073,37718616,-67053592),
   (-255946,-3715762,5482354),
   (44237,146331,-173944)]

def q : Row := mulR 332786368512000000000000000000000000000000000000000
  [(-260474412,-1119098259,3420461343),
   (-197488473,1706364797,-2796344735),
   (101951567,-762038205,978144544),
   (-12478632,176345696,-133302876),
   (-2280102,-19549845,6552990),
   (188447,756405,-52088)]

def v : Grid := scale 44371515801600000000000000000000000000000000000000000000
  [[(-1,0,0)],[(-2464,0,0)]]

def o : Grid := scale 44371515801600000000000000000000000000000000000000000000
  [[(37501,0,0)],[(2464,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target .plain (7/15) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus .plain (7/15) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature]
  <;> ring

lemma center_ok : centerOK .plain p q gC2 [] [] v [32] := by decide +kernel
lemma tail_ok : tailOK .plain (height .plain) p q o [29,35,41,50] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window .plain r) (hh : 0 < h)
    (hd : (divisor .plain:ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier .plain (7/15) (661/1000) r h F G H :=
  flat_certified gain_C2 target_eq surplus_eq (fun _ _ => rfl) (fun _ _ _ => rfl)
    center_ok tail_ok hr hh hd

end LowerPlain

end
end Solution.Field.Stein.Cert
