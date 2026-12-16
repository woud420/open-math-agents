import A211384Odd17Extend
import A211384MidLargeRow

/-!
# Eleven intervals for the multiplier 357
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
set_option exponentiation.threshold 26000

theorem small_357 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 5≤p) (hq₀ : 19040≤q) (hn : 36252160000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1945*common p q r < cost p q r := by
  have hx : 100000*Mid.left q 445≤231*q := by unfold Mid.left;omega
  have hy : 100000*4890600≤14*(p*q*r) := by omega
  apply Small.to_cost_odd hp hq hr hp₀ he hv (k:=11) (by decide : 1<4890600) (by decide : 0<357) (by decide)
    ((by decide : (2*2^1945)^11 ≤ 2^21410).trans large_357.le) _ hx hy (by decide)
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
  have line9 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<251) (by decide) (by decide) line8
  have line10 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<445) (by decide) (by decide) line9
  exact line10

theorem big_357 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (hq₀ : 1950≤q) (hn : 7488000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1945*common p q r < cost p q r := by
  have hx : 100000*Mid.left q 642≤208*q := by unfold Mid.left;omega
  have hy : 100000*4890600≤66*(p*q*r) := by omega
  apply to_cost_odd hp hq hr hp₀ he hv (k:=11) (by decide : 1<4890600) (by decide : 0<357) (by decide)
    ((by decide : (2*2^1945)^11 ≤ 2^21410).trans large_357.le) _ hx hy (by decide)
  intro G C hb ho
  have line0 := start_bridge hp₀ ho (by omega : 4≤q) hr.one_lt he hb
  have line1 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<3) (by decide) (by decide) line0
  have line2 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<5) (by decide) (by decide) line1
  have line3 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<9) (by decide) (by decide) line2
  have line4 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<17) (by decide) (by decide) line3
  have line5 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<33) (by decide) (by decide) line4
  have line6 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<63) (by decide) (by decide) line5
  have line7 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<120) (by decide) (by decide) line6
  have line8 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<222) (by decide) (by decide) line7
  have line9 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<392) (by decide) (by decide) line8
  have line10 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<642) (by decide) (by decide) line9
  exact line10

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.small_357
#print axioms A211384Short.Odd17.big_357
