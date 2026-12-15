import A211384GlobalOrbit
import A211384GlobalTab35

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxRecDepth 48000
set_option maxHeartbeats 50000000

def orbit113x109 : List OrbitRow :=
  [(6962,12,[5],[2,10]),(20402,12,[5],[2,10]),(40804,15,[2,8],[4,14]),(81608,15,[2,8],[8,13]),
   (201898,12,[5],[2,10]),(591658,12,[5],[2,10]),(754874,12,[5],[2,10]),(5278058,3,[2],[2]),
   (5855042,12,[5],[2,10]),(11607482,3,[2],[2])]

theorem cover113x109 : coversRow base35 tails35 orbit113x109=true := by decide +kernel

theorem check113x109 : (orbit113x109.all (viableRow tails35 113 109))=true := by decide +kernel

#print axioms cover113x109
#print axioms check113x109

end A211384GreedyTable.Fifth
