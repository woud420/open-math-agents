import A211384Odd17Short

/-!
# Successive interval comparisons for small first primes
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Odd17
open A211384GrowthTriple A211384Short.Triple
variable {p q r n m x y z t k u v d N G C B : ℕ}

open A211384Short.Mid
set_option exponentiation.threshold 16000

theorem small_3 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 5≤p) (hq₀ : 1050≤q) (hn : 110000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^468*common p q r < cost p q r := by
  have hx : 100000*Mid.left q 5≤20100*q := by unfold Mid.left;omega
  have hy : 100000*4934930≤4490*(p*q*r) := by omega
  apply Small.to_cost_odd hp hq hr hp₀ he hv (k:=3) (by decide : 1<4934930) (by decide : 0<3) (by decide)
    ((by decide : (2*2^468)^3 ≤ 2^1409).trans large_three.le) _ hx hy (by decide)
  intro G C hb ho
  have line0 := Small.start_bridge hp₀ ho (by omega : 80≤q) hr.one_lt he hb
  have line1 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<3) (by decide) (by decide) line0
  have line2 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<5) (by decide) (by decide) line1
  exact line2

theorem small_9 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 5≤p) (hq₀ : 2600≤q) (hn : 676000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^731*common p q r < cost p q r := by
  have hx : 100000*Mid.left q 14≤7200*q := by unfold Mid.left;omega
  have hy : 100000*4934930≤731*(p*q*r) := by omega
  apply Small.to_cost_odd hp hq hr hp₀ he hv (k:=5) (by decide : 1<4934930) (by decide : 0<9) (by decide)
    ((by decide : (2*2^731)^5 ≤ 2^3663).trans large_nine.le) _ hx hy (by decide)
  intro G C hb ho
  have line0 := Small.start_bridge hp₀ ho (by omega : 80≤q) hr.one_lt he hb
  have line1 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<3) (by decide) (by decide) line0
  have line2 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<5) (by decide) (by decide) line1
  have line3 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<8) (by decide) (by decide) line2
  have line4 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<14) (by decide) (by decide) line3
  exact line4

theorem small_33 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 5≤p) (hq₀ : 7200≤q) (hn : 5184000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^964*common p q r < cost p q r := by
  have hx : 100000*Mid.left q 44≤2290*q := by unfold Mid.left;omega
  have hy : 100000*4914000≤95*(p*q*r) := by omega
  apply Small.to_cost_odd hp hq hr hp₀ he hv (k:=7) (by decide : 1<4914000) (by decide : 0<33) (by decide)
    ((by decide : (2*2^964)^7 ≤ 2^6761).trans odd_33.le) _ hx hy (by decide)
  intro G C hb ho
  have line0 := Small.start_bridge hp₀ ho (by omega : 80≤q) hr.one_lt he hb
  have line1 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<3) (by decide) (by decide) line0
  have line2 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<5) (by decide) (by decide) line1
  have line3 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<8) (by decide) (by decide) line2
  have line4 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<14) (by decide) (by decide) line3
  have line5 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<25) (by decide) (by decide) line4
  have line6 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<44) (by decide) (by decide) line5
  exact line6

theorem small_91 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 5≤p) (hq₀ : 11400≤q) (hn : 12996000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1198*common p q r < cost p q r := by
  have hx : 100000*Mid.left q 139≤730*q := by unfold Mid.left;omega
  have hy : 100000*4554000≤36*(p*q*r) := by omega
  apply Small.to_cost_odd hp hq hr hp₀ he hv (k:=9) (by decide : 1<4554000) (by decide : 0<91) (by decide)
    ((by decide : (2*2^1198)^9 ≤ 2^10797).trans odd_91.le) _ hx hy (by decide)
  intro G C hb ho
  have line0 := Small.start_bridge hp₀ ho (by omega : 80≤q) hr.one_lt he hb
  have line1 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<3) (by decide) (by decide) line0
  have line2 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<5) (by decide) (by decide) line1
  have line3 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<8) (by decide) (by decide) line2
  have line4 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<14) (by decide) (by decide) line3
  have line5 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<25) (by decide) (by decide) line4
  have line6 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<44) (by decide) (by decide) line5
  have line7 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<78) (by decide) (by decide) line6
  have line8 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<139) (by decide) (by decide) line7
  exact line8

theorem small_117 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 5≤p) (hq₀ : 18750≤q) (hn : 35156250000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1260*common p q r < cost p q r := by
  have hx : 100000*Mid.left q 141≤717*q := by unfold Mid.left;omega
  have hy : 100000*4620000≤14*(p*q*r) := by omega
  apply Small.to_cost_odd hp hq hr hp₀ he hv (k:=9) (by decide : 1<4620000) (by decide : 0<117) (by decide)
    ((by decide : (2*2^1260)^9 ≤ 2^11351).trans odd_117.le) _ hx hy (by decide)
  intro G C hb ho
  have line0 := Small.start_bridge hp₀ ho (by omega : 80≤q) hr.one_lt he hb
  have line1 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<3) (by decide) (by decide) line0
  have line2 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<5) (by decide) (by decide) line1
  have line3 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<8) (by decide) (by decide) line2
  have line4 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<14) (by decide) (by decide) line3
  have line5 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<25) (by decide) (by decide) line4
  have line6 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<44) (by decide) (by decide) line5
  have line7 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<79) (by decide) (by decide) line6
  have line8 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<141) (by decide) (by decide) line7
  exact line8

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.small_3
#print axioms A211384Short.Odd17.small_9
#print axioms A211384Short.Odd17.small_33
#print axioms A211384Short.Odd17.small_91
#print axioms A211384Short.Odd17.small_117
