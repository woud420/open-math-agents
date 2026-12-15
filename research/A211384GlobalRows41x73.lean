import A211384GlobalOrbit
import A211384GlobalTab35

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxRecDepth 48000
set_option maxHeartbeats 50000000

def orbit41x73 : List OrbitRow :=
  [(6962,12,[5],[2,10]),(20402,12,[5],[2,10]),(40804,8,[1],[4]),
   (81608,37,[4,33],[6,8,14,23,29,31]),(201898,12,[5],[2,10]),(591658,12,[5],[2,10]),
   (754874,12,[5],[2,10]),(5278058,3,[2],[2]),(5855042,12,[5],[2,10]),(11607482,3,[2],[2])]

theorem cover41x73 : coversRow base35 tails35 orbit41x73=true := by decide +kernel

theorem check41x73 : (orbit41x73.all (viableRow tails35 41 73))=true := by decide +kernel

#print axioms cover41x73
#print axioms check41x73

end A211384GreedyTable.Fifth
