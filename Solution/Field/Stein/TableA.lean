import Solution.Field.Stein.Reference

/-!
# Walk certificates at the upper interpolation endpoints, part 1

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

namespace UpperSlim

def p : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(396184,2612651,-2559932),
   (437165,415217,-1165034),
   (44560,-24924,-279029),
   (-9182,-44913,1601),
   (199,3187,-41983),
   (-695,-1926,10050)]

def q : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-1140531,-489216,1276263),
   (-93450,564897,163037),
   (140555,-95179,328261),
   (-28169,215261,-545751),
   (26024,-65500,201219),
   (-5255,2484,-70392)]

def x : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(4101358,4296438,-18345352),
   (-2115460,-2488266,16050142),
   (719487,900615,-7114694),
   (-105820,-159410,1272681),
   (5198,9255,-75295)]

def y : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(5695630,-51201616,83836070),
   (-6176840,44958238,-48645544),
   (2258390,-14382361,6590216),
   (-310371,2007108,145393),
   (11837,-108021,-33116)]

def v : Grid := scale 133114547404800000000000000000000000000000000000000000000
  [[(2493,0,0)],[(-1760,0,0)]]

def o : Grid := scale 532458189619200000000000000000000000000000000000000000000
  [[(5593,0,0)],[(440,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .slim) 1 r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .slim) 1 r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 138660986880000000000000000000000000000000000000000000
  [(25281,-170448,287296),
   (-46746,157584,0),
   (21609,0,0)]

def b : Row := mulR 2218575790080000000000000000000000000000000000000000000
  [(9,-804,17956)]

def f : Side → Row
  | .flat => mulR 1645961378660352000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 277321973760000000000000000000000000000000000000000000000
      [(4395,2040,-1360),
       (714,0,0)]
  | .second => mulR 11092878950400000000000000000000000000000000000000000000
      [(54531,105000,-70000),
       (36750,0,0)]
  | .third => mulR 11092878950400000000000000000000000000000000000000000000
      [(-31329,174000,-116000),
       (60900,0,0)]
  | .fourth => mulR 33278636851200000000000000000000000000000000000000000000
      [(-47953,84000,-56000),
       (29400,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .slim) r (7/20*1*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .slim) r (7/20*1) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .slim) i r (7/20*1*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .slim) p q gA1 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .slim) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .slim) p q x y [29,33,40] := by decide +kernel
lemma tail_ok : tailOK (.part .slim) (cuts (.part .slim)).edge x y o [43,56,62,72] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .slim) r) (hh : 0 < h)
    (hd : (divisor (.part .slim):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .slim) 1 (19/20) r h F G H :=
  certified gain_A1 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end UpperSlim

namespace UpperLight

def p : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(368195,2460904,-2315465),
   (415353,415097,-1139321),
   (39670,-48519,-113012),
   (-5728,-21329,-103869),
   (-1161,-11166,-2079),
   (-570,532,3669)]

def q : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-1112729,-473561,1225898),
   (-104882,547311,-420572),
   (131145,-5120,-2659),
   (-22201,141750,682791),
   (24155,-33712,-650356),
   (-5268,-4201,114424)]

def x : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(3451604,4122273,-10023933),
   (-1507429,-3261701,8680245),
   (450447,1254823,-3909594),
   (-56570,-197406,673398),
   (2217,9728,-38433)]

def y : Row := mulR 332786368512000000000000000000000000000000000000000000
  [(-672130,15402827,-24917990),
   (7077,-16330920,34896965),
   (11372,5939665,-15452441),
   (34075,-822404,2580604),
   (-6052,32028,-145190)]

def v : Grid := scale 44371515801600000000000000000000000000000000000000000000
  [[(7109,0,0)],[(-5280,0,0)]]

def o : Grid := scale 11092878950400000000000000000000000000000000000000000000
  [[(266569,0,0)],[(21120,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .light) 1 r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .light) 1 r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 404740177920000000000000000000000000000000000000000000
  [(28561,-181168,287296),
   (-49686,157584,0),
   (21609,0,0)]

def b : Row := mulR 1618960711680000000000000000000000000000000000000000000
  [(121,-5896,71824)]

def f : Side → Row
  | .flat => mulR 1608522912202752000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 11092878950400000000000000000000000000000000000000000000
      [(99819,51000,-34000),
       (17850,0,0)]
  | .second => mulR 11092878950400000000000000000000000000000000000000000000
      [(36753,105000,-70000),
       (36750,0,0)]
  | .third => mulR 11092878950400000000000000000000000000000000000000000000
      [(-59829,174000,-116000),
       (60900,0,0)]
  | .fourth => mulR 232950457958400000000000000000000000000000000000000000000
      [(-8831,12000,-8000),
       (4200,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .light) r (7/20*1*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .light) r (7/20*1) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .light) i r (7/20*1*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .light) p q gB1 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .light) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .light) p q x y [29,33,40] := by decide +kernel
lemma tail_ok : tailOK (.part .light) (cuts (.part .light)).edge x y o [43,56,62,72] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .light) r) (hh : 0 < h)
    (hd : (divisor (.part .light):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .light) 1 (24/25) r h F G H :=
  certified gain_B1 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end UpperLight

namespace UpperMid

def p : Row := mulR 332786368512000000000000000000000000000000000000000
  [(348514472,2325268283,-2069090619),
   (397879217,377651469,-769732584),
   (35219879,19049786,-80408290),
   (254726,-79772423,-214405145),
   (-4624751,7444711,36612011),
   (196685,-1215405,4431555),
   (-60256,-169216,-894491)]

def q : Row := mulR 332786368512000000000000000000000000000000000000000
  [(-1097332742,-421721222,1150440089),
   (-80452926,404586855,-3423125431),
   (27744224,218419916,3344876521),
   (93473353,132451169,-1463723506),
   (-36812508,-103280348,-16036018),
   (9745901,23491305,37366003),
   (-1462122,-3131804,1759786)]

def x : Row := mulR 332786368512000000000000000000000000000000000000000
  [(1795157644,1851161432,-6905595813),
   (283343773,-577486044,5881651075),
   (-339699937,73965851,-2911896818),
   (108533596,30521681,572499216),
   (-13998567,-9467963,-42310353),
   (607276,595414,791871)]

def y : Row := mulR 332786368512000000000000000000000000000000000000000
  [(11809257791,-66318316020,81317336720),
   (-12813948049,66702502265,-57456086224),
   (5339938971,-25337834525,8823357309),
   (-1104272479,4541650893,877652698),
   (117588852,-377688745,-299533649),
   (-5294429,10939638,18398472)]

def v : Grid := scale 1464260021452800000000000000000000000000000000000000000000
  [[(207,0,0)],[(-160,0,0)]]

def o : Grid := scale 4259665516953600000000000000000000000000000000000000000000
  [[(689,0,0)],[(55,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .mid) 1 r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .mid) 1 r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 693304934400000000000000000000000000000000000000000000
  [(25281,-170448,287296),
   (-46746,157584,0),
   (21609,0,0)]

def b : Row := mulR 11092878950400000000000000000000000000000000000000000000
  [(9,-804,17956)]

def f : Side → Row
  | .flat => mulR 1574079523061760000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 11092878950400000000000000000000000000000000000000000000
      [(92103,51000,-34000),
       (17850,0,0)]
  | .second => mulR 11092878950400000000000000000000000000000000000000000000
      [(23757,105000,-70000),
       (36750,0,0)]
  | .third => mulR 11092878950400000000000000000000000000000000000000000000
      [(-80097,174000,-116000),
       (60900,0,0)]
  | .fourth => mulR 33278636851200000000000000000000000000000000000000000000
      [(-71513,84000,-56000),
       (29400,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .mid) r (7/20*1*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .mid) r (7/20*1) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .mid) i r (7/20*1*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .mid) p q gB1 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .mid) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .mid) p q x y [29,33,40] := by decide +kernel
lemma tail_ok : tailOK (.part .mid) (cuts (.part .mid)).edge x y o [43,56,62,72] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .mid) r) (hh : 0 < h)
    (hd : (divisor (.part .mid):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .mid) 1 (24/25) r h F G H :=
  certified gain_B1 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end UpperMid

namespace UpperUpper

def p : Row := mulR 332786368512000000000000000000000000000000000000000
  [(324096224,2177838751,-1665388084),
   (374573254,463860969,-1083678615),
   (42433257,-124764975,327870910),
   (-7540395,99236358,-401371031),
   (634938,-89683755,53752260),
   (-1477826,18846362,19754260),
   (121008,-1325574,-3200942)]

def q : Row := mulR 332786368512000000000000000000000000000000000000000
  [(-1078450977,-372951515,440029971),
   (-78489639,71829604,862629313),
   (-18753222,406344990,-1219954159),
   (148243837,248934916,2366972003),
   (-69808015,-193267189,-1839035330),
   (18311788,39525940,433158215),
   (-2318306,-3705451,-27939642)]

def x : Row := mulR 332786368512000000000000000000000000000000000000000
  [(2269657044,2947681679,-9646202024),
   (-228121184,-2461891410,9852814390),
   (-152833629,984410812,-4562113870),
   (71912650,-159510590,934035922),
   (-10116288,9146849,-85565199),
   (444468,-106027,2869466)]

def y : Row := mulR 332786368512000000000000000000000000000000000000000
  [(-2133447118,9153603494,-27787504886),
   (1203751203,-11629134245,62263045748),
   (-224078523,5605291699,-39857419433),
   (-28216172,-1195211200,10518594862),
   (16042744,121665468,-1235456209),
   (-1509605,-5357612,53785696)]

def v : Grid := scale 133114547404800000000000000000000000000000000000000000000
  [[(2187,0,0)],[(-1760,0,0)]]

def o : Grid := scale 33278636851200000000000000000000000000000000000000000000
  [[(87427,0,0)],[(7040,0,0)]]

lemma target_eq (r z d : ℝ) : eval r z d v = denom * target (.part .upper) 1 r d := by
  rw [v,eval_scale]
  norm_num [eval,row,val,value,denom,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

lemma surplus_eq (r z d : ℝ) : eval r z d o = denom * surplus (.part .upper) 1 r d := by
  rw [o,eval_scale]
  norm_num [eval,row,val,value,denom,surplus,roof,target,charge,curvature,Band.gain,Band.rates,Band.maximum]
  <;> ring

def a : Row := mulR 1101131366400000000000000000000000000000000000000000000
  [(19321,-149008,287296),
   (-40866,157584,0),
   (21609,0,0)]

def b : Row := mulR 70472407449600000000000000000000000000000000000000000000
  [(1,134,4489)]

def f : Side → Row
  | .flat => mulR 1536641056604160000000000000000000000000000000000000000000000
      [(1,0,0)]
  | .first => mulR 11092878950400000000000000000000000000000000000000000000
      [(84087,51000,-34000),
       (17850,0,0)]
  | .second => mulR 22185757900800000000000000000000000000000000000000000000
      [(5199,52500,-35000),
       (18375,0,0)]
  | .third => mulR 44371515801600000000000000000000000000000000000000000000
      [(-25206,43500,-29000),
       (15225,0,0)]
  | .fourth => mulR 133114547404800000000000000000000000000000000000000000000
      [(-20351,21000,-14000),
       (7350,0,0)]

lemma short_eq (r z : ℝ) : row r z a = denom * penalty (.part .upper) r (7/20*1*z) := by
  rw [a,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma long_eq (r z : ℝ) : row r z b = denom * penalty (.part .upper) r (7/20*1) := by
  rw [b,row_mul]
  norm_num [row,val,value,denom,penalty,Band.penalty,Band.line,curvature,Band.rates]
  <;> ring

lemma line_eq (i : Side) (r z : ℝ) : row r z (f i) = denom * line (.part .upper) i r (7/20*1*z) := by
  cases i <;> rw [f,row_mul] <;>
    norm_num [row,val,value,denom,line,Band.support,Band.intercept,Side.slope,
      Band.maximum,Band.rates] <;> ring

lemma center_ok : centerOK (.part .upper) p q gB1 a b v [30] := by decide +kernel
lemma middle_ok : middleOK (.part .upper) x y v f := by decide +kernel
lemma join_ok : joinOK (.part .upper) p q x y [29,33,40] := by decide +kernel
lemma tail_ok : tailOK (.part .upper) (cuts (.part .upper)).edge x y o [43,56,62,72] := by decide +kernel

theorem barrier {r h : ℝ} (hr : Window (.part .upper) r) (hh : 0 < h)
    (hd : (divisor (.part .upper):ℝ)*h^2 ≤ 1) :
    ∃ F G H, Barrier (.part .upper) 1 (24/25) r h F G H :=
  certified gain_B1 target_eq surplus_eq short_eq long_eq line_eq
    center_ok middle_ok join_ok tail_ok hr hh hd

end UpperUpper

end
end Solution.Field.Stein.Cert
