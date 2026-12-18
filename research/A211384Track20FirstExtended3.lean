import A211384Track20FirstOuter

/-!
# Comparing every scale 3 row through 1666666 with its earlier values
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
set_option maxHeartbeats 650000000 in
theorem extended_row_3 (hz : 10990≤z) (hl : 3*z≤y) (hy : y≤1666666) :
    mult 3 z≤ mult 3 y :=
  compareOuter_sound (xs:=[
    (13836, [38999, 66689, 109889, 228227, 503879, 1165709, 1666666]),
    (20085, [55691, 86909, 144899, 263339, 621179, 1480919, 1666666]),
    (30210, [70979, 88739, 144899, 232049, 451439, 1021019, 1666666]),
    (42269, [123479, 178709, 297329, 550619, 1165709, 1666666]),
    (60802, [178199, 248975, 376739, 724469, 1515359, 1666666]),
    (92460, [210209, 232049, 263339, 363629, 550619, 1021019, 1666666]),
    (140299, [368675, 495689, 755819, 1352009, 1666666]),
    (208392, [526889, 727319, 1130879, 1666666]),
    (299026, [727319, 937649, 1381379, 1666666]),
    (436421, [1130879, 1515359, 1666666]),
    (555555, [1666666])])
    (by decide +kernel) (show 10990≤z from hz) hl hy (by omega)

end A211384Track20
#print axioms A211384Track20.extended_row_3
