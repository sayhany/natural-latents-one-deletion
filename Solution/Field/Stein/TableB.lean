import Solution.Field.Stein.Reference

/-!
# Walk certificates at the upper interpolation endpoints, part 2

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

namespace UpperHeavy

def p : Row := mulR 3327863685120000000000000000000000000000000000000000
  [(28666825,197574308,-115640523),
   (34521898,45943474,-68414354),
   (3735893,-1827054,-15305579),
   (652565,1443368,7193424),
   (-904223,-6381201,-12870406),
   (102534,1651693,4635830),
   (-11445,-145794,-400369)]

def q : Row := mulR 3327863685120000000000000000000000000000000000000000
  [(-104243272,-50542405,76205895),
   (-9468782,53348286,21312170),
   (-11133251,-69459025,-86813685),
   (26272862,175827552,299442445),
   (-10996311,-106126791,-258737574),
   (2054335,23075123,72051142),
   (-176102,-1542479,-5590937)]

def x : Row := mulR 3327863685120000000000000000000000000000000000000000
  [(212761054,381949760,-149246218),
   (-19492434,-340442153,102387935),
   (-16372105,130476587,-68399279),
   (7006446,-20940936,15928103),
   (-921138,1336364,-1499731),
   (38151,-26283,49748)]

def y : Row := mulR 3327863685120000000000000000000000000000000000000000
  [(-337304398,-527563990,2835102169),
   (261145424,493879227,-1858159670),
   (-78806988,-174951887,86652320),
   (7238965,34879560,146800677),
   (672741,-3147163,-32032314),
   (-106362,50639,1926387)]

def v : Grid := scale 2893794508800000000000000000000000000000000000000000000
  [[(94203,0,0)],[(-80960,0,0)]]

def o : Grid := scale 361724313600000000000000000000000000000000000000000000
  [[(7930601,0,0)],[(647680,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .heavy) 1 r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .heavy) 1 r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 1766327648256000000000000000000000000000000000000000000
  [(15376,-132928,287296),
   (-36456,157584,0),
   (21609,0,0)]

def b : Row := mulR 1766327648256000000000000000000000000000000000000000000
  [(529,24656,287296)]

def f : Side → Row
  | .flat => mulR 1477363484712960000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 11092878950400000000000000000000000000000000000000000000
      [(72789,51000,-34000),
       (17850,0,0)]
  | .second => mulR 22185757900800000000000000000000000000000000000000000000
      [(-3819,52500,-35000),
       (18375,0,0)]
  | .third => mulR 22185757900800000000000000000000000000000000000000000000
      [(-64029,87000,-58000),
       (30450,0,0)]
  | .fourth => mulR 465900915916800000000000000000000000000000000000000000000
      [(-6727,6000,-4000),
       (2100,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .heavy) r (7/20*1*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .heavy) r (7/20*1) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .heavy) i r (7/20*1*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .heavy) p q gB1 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .heavy) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .heavy) p q x y [27,33,38,46,52] := by decide +kernel
lemma tail_ok : tailOK (.part .heavy) (cuts (.part .heavy)).edge x y o [43,56,62,72] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .heavy) r) (hh : 0 < h)
    (hd : (divisor (.part .heavy):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .heavy) 1 (24/25) r h F G H :=
  certified gain_B1 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end UpperHeavy

namespace UpperLarge

def p : Row := mulR 3327863685120000000000000000000000000000000000000000
  [(23492718,176048773,-40141046),
   (36476154,30553442,-77320520),
   (-5859446,14394555,96737767),
   (9386109,-7269108,-109124647),
   (-4867699,-7080996,42147356),
   (902544,2785904,-6207240),
   (-64347,-269027,325951)]

def q : Row := mulR 3327863685120000000000000000000000000000000000000000
  [(-107241112,-15517174,-77553018),
   (12372418,-40882375,64317574),
   (-60531208,75262986,274491795),
   (68224236,131173575,-366151724),
   (-25092943,-113665438,107634969),
   (3312633,25658251,-2690632),
   (-65633,-1518624,-1646776)]

def x : Row := mulR 3327863685120000000000000000000000000000000000000000
  [(197910087,626467818,-892002053),
   (-21130532,-535358484,810493494),
   (-13733990,184619057,-301584060),
   (5866317,-28000062,51878122),
   (-737303,1825426,-4148030),
   (28997,-41380,124158)]

def y : Row := mulR 3327863685120000000000000000000000000000000000000000
  [(540479877,173039508,-1312555340),
   (-506290980,-1097589920,3576652501),
   (162923838,688787110,-2245960024),
   (-26716826,-160224558,573695984),
   (2657049,16431577,-65086538),
   (-133558,-657571,2749538)]

def v : Grid := scale 7830267494400000000000000000000000000000000000000000000
  [[(31881,0,0)],[(-29920,0,0)]]

def o : Grid := scale 3915133747200000000000000000000000000000000000000000000
  [[(721213,0,0)],[(59840,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .large) 1 r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .large) 1 r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 72414313788211200000000000000000000000000000000000000
  [(443556,-4162500,9765625),
   (-932400,4375000,0),
   (490000,0,0)]

def b : Row := mulR 72414313788211200000000000000000000000000000000000000
  [(1156,212500,9765625)]

def f : Side → Row
  | .flat => mulR 1409350270648320000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 11092878950400000000000000000000000000000000000000000000
      [(59913,51000,-34000),
       (17850,0,0)]
  | .second => mulR 155300305305600000000000000000000000000000000000000000000
      [(-2016,7500,-5000),
       (2625,0,0)]
  | .third => mulR 44371515801600000000000000000000000000000000000000000000
      [(-39804,43500,-29000),
       (15225,0,0)]
  | .fourth => mulR 33278636851200000000000000000000000000000000000000000000
      [(-108821,84000,-56000),
       (29400,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .large) r (7/20*1*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .large) r (7/20*1) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .large) i r (7/20*1*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .large) p q gB1 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .large) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .large) p q x y [27,33,38,46,52] := by decide +kernel
lemma tail_ok : tailOK (.part .large) (cuts (.part .large)).edge x y o [43,56,62,72] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .large) r) (hh : 0 < h)
    (hd : (divisor (.part .large):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .large) 1 (24/25) r h F G H :=
  certified gain_B1 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end UpperLarge

namespace UpperLast

def p : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(227506,1816490,-949432),
   (330734,279983,-846183),
   (24935,121835,468464),
   (3361,-165894,-549584),
   (-6576,19959,158651),
   (293,-5,-11171)]

def q : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-1038081,-471856,321046),
   (-77412,262428,-356127),
   (-35568,609369,2969644),
   (118015,-109849,-2707984),
   (-28916,-79727,663733),
   (798,14056,-48882)]

def x : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(2891514,1384712,-1647233),
   (-1144797,-1066069,742350),
   (230232,390531,-306670),
   (-15902,-49257,43477),
   (137,1757,-1936)]

def y : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(1396403,8612084,-30373989),
   (-1406173,-7596868,31857908),
   (257389,2088713,-11174241),
   (5705,-185167,1492671),
   (-2541,2265,-66963)]

def v : Grid := scale 23150356070400000000000000000000000000000000000000000000
  [[(10191,0,0)],[(-10120,0,0)]]

def o : Grid := scale 723448627200000000000000000000000000000000000000000000
  [[(3869203,0,0)],[(323840,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .last) 1 r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .last) 1 r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 1800961523712000000000000000000000000000000000000000
  [(21650409,-162855000,306250000),
   (-32571000,122500000,0),
   (12250000,0,0)]

def b : Row := mulR 1800961523712000000000000000000000000000000000000000
  [(1329409,-40355000,306250000)]

def f : Side → Row
  | .flat => mulR 1371163034861568000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 11092878950400000000000000000000000000000000000000000000
      [(49989,51000,-34000),
       (17850,0,0)]
  | .second => mulR 77650152652800000000000000000000000000000000000000000000
      [(-6561,15000,-10000),
       (5250,0,0)]
  | .third => mulR 277321973760000000000000000000000000000000000000000000000
      [(-7515,6960,-4640),
       (2436,0,0)]
  | .fourth => mulR 33278636851200000000000000000000000000000000000000000000
      [(-122873,84000,-56000),
       (29400,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .last) r (7/20*1*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .last) r (7/20*1) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .last) i r (7/20*1*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .last) p q gB1 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .last) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .last) p q x y [29,33,40] := by decide +kernel
lemma tail_ok : tailOK (.part .last) (cuts (.part .last)).edge x y o [43,56,62,72] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .last) r) (hh : 0 < h)
    (hd : (divisor (.part .last):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .last) 1 (24/25) r h F G H :=
  certified gain_B1 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end UpperLast

namespace UpperWide

def p : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(123669,1984477,-2680915),
   (354498,176728,-415678),
   (24198,-81897,-618501),
   (-10792,-41113,218942),
   (-439,-1602,-39399),
   (-673,-1330,1302)]

def q : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-1037904,-184726,1729382),
   (-29601,231682,7327296),
   (30608,441272,-7309094),
   (92153,-219810,2566277),
   (-35438,-2374,-243339),
   (4185,14660,10904)]

def v : Grid := scale 33278636851200000000000000000000000000000000000000000000
  [[(7359,-6968,0)],[(-7040,0,0)]]

def o : Grid := scale 66557273702400000000000000000000000000000000000000000000
  [[(17401,-6968,0)],[(3520,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target .wide 1 r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus .wide 1 r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature]
  <;> ring

lemma center_ok : centerOK .wide p q gB1 [] [] v [32] := by decide +kernel
lemma tail_ok : tailOK .wide (height .wide) p q o [29,35,41,50] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window .wide r) (hh : 0 < h)
    (hd : (divisor .wide:ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier .wide 1 (24/25) r h F G H :=
  flat_certified gain_B1 target_eq surplus_eq (fun _ _ => rfl) (fun _ _ _ => rfl)
    center_ok tail_ok hr hh hd

end UpperWide

namespace UpperLow

def p : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(214802,1690032,-3503831),
   (363336,65370,-1114516),
   (74390,341227,834714),
   (-22050,-156337,-360352),
   (1728,17416,55365),
   (-670,-1386,-2932)]

def q : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-1263651,-699293,3041450),
   (-336386,-1044644,-974116),
   (123487,259505,-449113),
   (-14331,-283569,-317738),
   (1700,46884,98676),
   (-346,-1811,-6303)]

def v : Grid := scale 133114547404800000000000000000000000000000000000000000000
  [[(2493,0,0)],[(-1760,0,0)]]

def o : Grid := scale 133114547404800000000000000000000000000000000000000000000
  [[(10007,0,0)],[(1760,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target .low 1 r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus .low 1 r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature]
  <;> ring

lemma center_ok : centerOK .low p q gB1 [] [] v [32] := by decide +kernel
lemma tail_ok : tailOK .low (height .low) p q o [29,35,41,50] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window .low r) (hh : 0 < h)
    (hd : (divisor .low:ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier .low 1 (24/25) r h F G H :=
  flat_certified gain_B1 target_eq surplus_eq (fun _ _ => rfl) (fun _ _ _ => rfl)
    center_ok tail_ok hr hh hd

end UpperLow

namespace UpperPlain

def p : Row := mulR 3327863685120000000000000000000000000000000000000000
  [(-8528864,268126833,-268123786),
   (20919870,50683371,-102524664),
   (1475841,2573600,-21523196),
   (23867,-3167551,4877799),
   (-106290,205237,-1004468),
   (5539,-67179,60140),
   (-2250,1025,-1938)]

def q : Row := mulR 3327863685120000000000000000000000000000000000000000
  [(-37056879,-512164914,1603617008),
   (6912862,-135597357,400864868),
   (-5325688,86379901,-74945964),
   (7158110,-39145717,4360301),
   (-1781581,7142795,3820067),
   (86294,-445053,-403712),
   (6884,18521,15378)]

def v : Grid := scale 33278636851200000000000000000000000000000000000000000000
  [[(5297,0,0)],[(-5280,0,0)]]

def o : Grid := scale 99835910553600000000000000000000000000000000000000000000
  [[(14901,0,0)],[(1760,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target .plain (3/4) r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus .plain (3/4) r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature]
  <;> ring

lemma center_ok : centerOK .plain p q gC1 [] [] v [27,33,50] := by decide +kernel
lemma tail_ok : tailOK .plain (height .plain) p q o [27,32,36,41,48,55,63] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window .plain r) (hh : 0 < h)
    (hd : (divisor .plain:ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier .plain (3/4) (661/1000) r h F G H :=
  flat_certified gain_C1 target_eq surplus_eq (fun _ _ => rfl) (fun _ _ _ => rfl)
    center_ok tail_ok hr hh hd

end UpperPlain

end
end Solution.Field.Stein.Cert
