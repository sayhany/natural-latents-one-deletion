import Solution.Field.Stein.Reference

/-!
# Walk certificates at the lower interpolation endpoints, part 1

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

namespace LowerSlim

def p : Row := mulR 33278636851200000000000000000000000000000000000000000
  [(-728794,26102639,-25615770),
   (2111144,4639607,-8657350),
   (95939,1087221,-3807596),
   (30122,-356322,162000),
   (-12564,57897,-67504),
   (592,-3736,-7422)]

def q : Row := mulR 33278636851200000000000000000000000000000000000000000
  [(-4981498,-54493742,282414973),
   (-1429438,45830594,-239136229),
   (962124,-43298573,244655160),
   (-15014,16257415,-88163713),
   (1211,-2773136,15046594),
   (-1566,155680,-931609)]

def x : Row := mulR 33278636851200000000000000000000000000000000000000000
  [(9081199,-47709730,178030621),
   (-4889315,40653289,-111341459),
   (1893583,-1399313,8776259),
   (-184864,-1066089,87024),
   (2548,95656,-16344)]

def y : Row := mulR 33278636851200000000000000000000000000000000000000000
  [(116536444,575903203,-1468500365),
   (-51484339,-492234945,918157418),
   (12105722,94199282,-90652190),
   (-1342592,-6928181,5420801),
   (48020,108612,-280924)]

def v : Grid := scale 33278636851200000000000000000000000000000000000000000000
  [[(5297,0,0)],[(-5280,0,0)]]

def o : Grid := scale 33278636851200000000000000000000000000000000000000000000
  [[(94163,0,0)],[(5280,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .slim) (3/4) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .slim) (3/4) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 8666311680000000000000000000000000000000000000000000
  [(404496,-2727168,4596736),
   (-560952,1891008,0),
   (194481,0,0)]

def b : Row := mulR 8666311680000000000000000000000000000000000000000000
  [(38025,-836160,4596736)]

def f : Side → Row
  | .flat => mulR 1645961378660352000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 138660986880000000000000000000000000000000000000000000000
      [(8790,4080,-2720),
       (1071,0,0)]
  | .second => mulR 5546439475200000000000000000000000000000000000000000000
      [(109062,210000,-140000),
       (55125,0,0)]
  | .third => mulR 11092878950400000000000000000000000000000000000000000000
      [(-31329,174000,-116000),
       (45675,0,0)]
  | .fourth => mulR 33278636851200000000000000000000000000000000000000000000
      [(-47953,84000,-56000),
       (22050,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .slim) r (7/20*(3/4)*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .slim) r (7/20*(3/4)) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .slim) i r (7/20*(3/4)*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .slim) p q gA2 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .slim) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .slim) p q x y [29,33,40] := by decide +kernel
lemma tail_ok : tailOK (.part .slim) (cuts (.part .slim)).edge x y o [43,56,62,72] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .slim) r) (hh : 0 < h)
    (hd : (divisor (.part .slim):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .slim) (3/4) (19/20) r h F G H :=
  certified gain_A2 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end LowerSlim

namespace LowerLight

def p : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-92440,2460945,-2331870),
   (188587,521570,-998808),
   (16345,11466,-145864),
   (-449,9868,-77917),
   (-752,-3473,11949),
   (53,255,-1918)]

def q : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-600947,-2979263,15471028),
   (-137220,5035520,-29388153),
   (136364,-6651868,44474637),
   (-25220,2871152,-19931556),
   (2777,-506221,3663957),
   (-195,28580,-220959)]

def x : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(1874694,7876106,-21004834),
   (-684275,-6450019,21852052),
   (189152,2414353,-9167677),
   (-20478,-342118,1394233),
   (735,15884,-70869)]

def y : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(8476250,-85365048,144423863),
   (-9926902,71908525,-103730699),
   (3366663,-21044772,33052968),
   (-436771,2417093,-3872808),
   (18850,-96408,155600)]

def v : Grid := scale 11092878950400000000000000000000000000000000000000000000
  [[(14411,0,0)],[(-15840,0,0)]]

def o : Grid := scale 22185757900800000000000000000000000000000000000000000000
  [[(140297,0,0)],[(7920,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .light) (3/4) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .light) (3/4) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 25296261120000000000000000000000000000000000000000000
  [(456976,-2898688,4596736),
   (-596232,1891008,0),
   (194481,0,0)]

def b : Row := mulR 25296261120000000000000000000000000000000000000000000
  [(55225,-1007680,4596736)]

def f : Side → Row
  | .flat => mulR 1608522912202752000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 5546439475200000000000000000000000000000000000000000000
      [(199638,102000,-68000),
       (26775,0,0)]
  | .second => mulR 5546439475200000000000000000000000000000000000000000000
      [(73506,210000,-140000),
       (55125,0,0)]
  | .third => mulR 11092878950400000000000000000000000000000000000000000000
      [(-59829,174000,-116000),
       (45675,0,0)]
  | .fourth => mulR 232950457958400000000000000000000000000000000000000000000
      [(-8831,12000,-8000),
       (3150,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .light) r (7/20*(3/4)*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .light) r (7/20*(3/4)) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .light) i r (7/20*(3/4)*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .light) p q gB2 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .light) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .light) p q x y [29,33,40] := by decide +kernel
lemma tail_ok : tailOK (.part .light) (cuts (.part .light)).edge x y o [43,56,62,72] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .light) r) (hh : 0 < h)
    (hd : (divisor (.part .light):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .light) (3/4) (24/25) r h F G H :=
  certified gain_B2 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end LowerLight

namespace LowerMid

def p : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-93449,2319851,-2054929),
   (176543,512585,-990138),
   (29898,-146307,688053),
   (-6301,78291,-470818),
   (292,-16066,84580),
   (-7,951,-6103)]

def q : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-467579,-4769545,22512277),
   (-228739,3777656,-17808101),
   (77933,-1258997,8901564),
   (14730,118114,-1795476),
   (-5342,14735,186258),
   (316,-2795,-12554)]

def x : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-44721,1852061,1148),
   (208150,815936,-1717064),
   (37546,-296753,141982),
   (-8961,31747,34593),
   (386,-1354,-3525)]

def y : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(16396311,-39224601,31479225),
   (-11536269,18687634,-5836701),
   (3009373,-2929072,836184),
   (-338945,95221,-96043),
   (13587,5958,6104)]

def v : Grid := scale 366065005363200000000000000000000000000000000000000000000
  [[(403,0,0)],[(-480,0,0)]]

def o : Grid := scale 33278636851200000000000000000000000000000000000000000000
  [[(92867,0,0)],[(5280,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .mid) (3/4) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .mid) (3/4) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 43331558400000000000000000000000000000000000000000000
  [(404496,-2727168,4596736),
   (-560952,1891008,0),
   (194481,0,0)]

def b : Row := mulR 43331558400000000000000000000000000000000000000000000
  [(38025,-836160,4596736)]

def f : Side → Row
  | .flat => mulR 1574079523061760000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 5546439475200000000000000000000000000000000000000000000
      [(184206,102000,-68000),
       (26775,0,0)]
  | .second => mulR 5546439475200000000000000000000000000000000000000000000
      [(47514,210000,-140000),
       (55125,0,0)]
  | .third => mulR 11092878950400000000000000000000000000000000000000000000
      [(-80097,174000,-116000),
       (45675,0,0)]
  | .fourth => mulR 33278636851200000000000000000000000000000000000000000000
      [(-71513,84000,-56000),
       (22050,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .mid) r (7/20*(3/4)*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .mid) r (7/20*(3/4)) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .mid) i r (7/20*(3/4)*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .mid) p q gB2 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .mid) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .mid) p q x y [29,33,40] := by decide +kernel
lemma tail_ok : tailOK (.part .mid) (cuts (.part .mid)).edge x y o [43,56,62,72] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .mid) r) (hh : 0 < h)
    (hd : (divisor (.part .mid):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .mid) (3/4) (24/25) r h F G H :=
  certified gain_B2 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end LowerMid

namespace LowerUpper

def p : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-118883,2064155,-1507043),
   (121481,738505,-1197507),
   (64381,-317649,396222),
   (-13595,79869,-115099),
   (637,-7966,3219)]

def q : Row := []

def x : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(130254,4485197,4556674),
   (97559,-898327,-3991426),
   (30492,82766,725278),
   (-3703,-4900,-39383)]

def y : Row := []

def v : Grid := scale 33278636851200000000000000000000000000000000000000000000
  [[(4073,0,0)],[(-5280,0,0)]]

def o : Grid := scale 66557273702400000000000000000000000000000000000000000000
  [[(46051,0,0)],[(2640,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .upper) (3/4) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .upper) (3/4) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 68820710400000000000000000000000000000000000000000000
  [(309136,-2384128,4596736),
   (-490392,1891008,0),
   (194481,0,0)]

def b : Row := mulR 68820710400000000000000000000000000000000000000000000
  [(13225,-493120,4596736)]

def f : Side → Row
  | .flat => mulR 1536641056604160000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 5546439475200000000000000000000000000000000000000000000
      [(168174,102000,-68000),
       (26775,0,0)]
  | .second => mulR 5546439475200000000000000000000000000000000000000000000
      [(20796,210000,-140000),
       (55125,0,0)]
  | .third => mulR 11092878950400000000000000000000000000000000000000000000
      [(-100824,174000,-116000),
       (45675,0,0)]
  | .fourth => mulR 66557273702400000000000000000000000000000000000000000000
      [(-40702,42000,-28000),
       (11025,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .upper) r (7/20*(3/4)*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .upper) r (7/20*(3/4)) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .upper) i r (7/20*(3/4)*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .upper) p q gB2 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .upper) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .upper) p q x y [32,40] := by decide +kernel
lemma tail_ok : tailOK (.part .upper) (cuts (.part .upper)).edge x y o [52,63] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .upper) r) (hh : 0 < h)
    (hd : (divisor (.part .upper):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .upper) (3/4) (24/25) r h F G H :=
  certified gain_B2 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end LowerUpper

end
end Solution.Field.Stein.Cert
