import A211384Track20FirstBoxes

/-!
# Comparing every scale 5 row through 48000 with its earlier values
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
set_option maxHeartbeats 300000000 in
theorem finite_row_5 (hz : 1<z) (hl : 5*z≤y) (hy : y≤48000) :
    mult 5 z≤ mult 5 y :=
  compareRows_sound (xs:=[
    (3, [15, 43, 129, 449, 1763, 7751, 35489, 48000]),
    (8, [23, 37, 69, 145, 425, 1409, 5459, 22259, 48000]),
    (17, [55, 79, 139, 307, 809, 2705, 11213, 48000]),
    (37, [126, 194, 365, 881, 2659, 11045, 48000]),
    (70, [257, 425, 797, 2169, 6383, 26039, 48000]),
    (133, [487, 809, 1749, 4769, 17289, 48000]),
    (278, [869, 1259, 2621, 7289, 30799, 48000]),
    (494, [2165, 3869, 11123, 35489, 48000]),
    (978, [3749, 8483, 22259, 48000]),
    (2086, [7721, 17289, 45779, 48000]),
    (4506, [12809, 17289, 31163, 48000]),
    (8072, [45239, 48000]),
    (9141, [48000]),
    (9462, [48000]),
    (9558, [48000]),
    (9587, [48000]),
    (9596, [48000]),
    (9599, [48000]),
    (9600, [48000])])
    (by decide +kernel) (show 2≤z from hz) hl hy (by omega)

end A211384Track20
#print axioms A211384Track20.finite_row_5
