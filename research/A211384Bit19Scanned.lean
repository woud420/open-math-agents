import A211384Bit19Part15
import A211384Bit19Part100
import A211384Bit19Part108
import A211384Bit19Part151
import A211384Bit19Part292
import A211384Bit19Part532
import A211384Bit19Part772
import A211384Bit19Part1012
import A211384Bit19Part1252
import A211384Bit19Part1492
import A211384Bit19Part1732
import A211384Bit19Part1972
import A211384Bit19Part2212
import A211384Bit19Part2452
import A211384Bit19Part2692
import A211384Bit19Part2839
import A211384Bit19Part3079
import A211384Bit19Part3319
import A211384Bit19Part3559
import A211384Bit19Part3799
import A211384Bit19Part4039
import A211384Bit19Part4279
import A211384Bit19Part4519
import A211384Bit19Part4759
import A211384Bit19Part4999
import A211384Bit19Part5239
import A211384Bit19Part5479
import A211384Bit19Part5719
import A211384Bit19Part5959

namespace A211384Bit19

theorem range_15 : window 15 85 414500000 :=
  strip_15

theorem range_100 : window 100 8 875500000 :=
  strip_100

theorem range_108 : window 108 43 1097100000 :=
  strip_108

theorem range_151 : window 151 141 1249200000 :=
  strip_151

theorem range_292 : window 292 2547 1624700000 :=
  (window.add (window.add (window.add strip_292 strip_532) (window.add strip_772 (window.add strip_1012 strip_1252))) (window.add (window.add strip_1492 (window.add strip_1732 strip_1972)) (window.add strip_2212 (window.add strip_2452 strip_2692))))

theorem range_2839 : window 2839 3161 1988700000 :=
  (window.add (window.add (window.add strip_2839 (window.add strip_3079 strip_3319)) (window.add (window.add strip_3559 strip_3799) (window.add strip_4039 strip_4279))) (window.add (window.add strip_4519 (window.add strip_4759 strip_4999)) (window.add (window.add strip_5239 strip_5479) (window.add strip_5719 strip_5959))))

end A211384Bit19
#print axioms A211384Bit19.range_15
#print axioms A211384Bit19.range_100
#print axioms A211384Bit19.range_108
#print axioms A211384Bit19.range_151
#print axioms A211384Bit19.range_292
#print axioms A211384Bit19.range_2839
