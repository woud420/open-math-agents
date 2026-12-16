import A211384SuperTripleBelow
import A211384SuperTripleMiddle
import A211384SuperTripleUpper

/-!
# The first prime below 253
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Seven

theorem finite (hp : p.Prime) (hq : q.Prime) (ho : p<q) (hl : p<253) :
    Plan p q ∨ Special p q := by
  have hg : ∀ i : Fin 253, (i.val).Prime →
      (2≤ i.val ∧ i.val≤2) ∨
      (3≤ i.val ∧ i.val≤3) ∨
      (5≤ i.val ∧ i.val≤5) ∨
      (7≤ i.val ∧ i.val≤7) ∨
      (11≤ i.val ∧ i.val≤11) ∨
      (13≤ i.val ∧ i.val≤13) ∨
      (17≤ i.val ∧ i.val≤17) ∨
      (19≤ i.val ∧ i.val≤19) ∨
      (23≤ i.val ∧ i.val≤23) ∨
      (29≤ i.val ∧ i.val≤29) ∨
      (31≤ i.val ∧ i.val≤31) ∨
      (37≤ i.val ∧ i.val≤41) ∨
      (43≤ i.val ∧ i.val≤47) ∨
      (53≤ i.val ∧ i.val≤53) ∨
      (59≤ i.val ∧ i.val≤61) ∨
      (67≤ i.val ∧ i.val≤73) ∨
      (79≤ i.val ∧ i.val≤89) ∨
      (97≤ i.val ∧ i.val≤103) ∨
      (107≤ i.val ∧ i.val≤113) ∨
      (127≤ i.val ∧ i.val≤139) ∨
      (149≤ i.val ∧ i.val≤167) ∨
      (173≤ i.val ∧ i.val≤199) ∨
      (211≤ i.val ∧ i.val≤251) := by decide +kernel
  have hh := hg ⟨p,hl⟩ hp
  rcases hh with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact card_2 h.1 h.2 ho hq
  · exact card_3 h.1 h.2 ho hq
  · exact card_5 h.1 h.2 ho hq
  · exact card_7 h.1 h.2 ho hq
  · exact card_11 h.1 h.2 ho hq
  · exact card_13 h.1 h.2 ho hq
  · exact card_17 h.1 h.2 ho hq
  · exact card_19 h.1 h.2 ho hq
  · exact card_23 h.1 h.2 ho hq
  · exact card_29 h.1 h.2 ho hq
  · exact card_31 h.1 h.2 ho hq
  · exact card_37 h.1 h.2 ho hq
  · exact card_43 h.1 h.2 ho hq
  · exact card_53 h.1 h.2 ho hq
  · exact card_59 h.1 h.2 ho hq
  · exact card_67 h.1 h.2 ho hq
  · exact card_79 h.1 h.2 ho hq
  · exact card_97 h.1 h.2 ho hq
  · exact card_107 h.1 h.2 ho hq
  · exact card_127 h.1 h.2 ho hq
  · exact card_149 h.1 h.2 ho hq
  · exact card_173 h.1 h.2 ho hq
  · exact card_211 h.1 h.2 ho hq

end Seven

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Seven.finite
