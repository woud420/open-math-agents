import A211384Odd17Link

/-!
# Two odd quotients at overlapping intervals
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
set_option exponentiation.threshold 5000

theorem price_3 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (hq₀ : 320≤q) (hn : 33600000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^468*common p q r < cost p q r := by
  have hx : 100000*Mid.left q 5≤20400*q := by unfold Mid.left;omega
  apply odd_price hp hq hr hp₀ he hv (k:=3) (by decide : 1<4934930) (by decide : 0<3) (by decide)
    ((by decide : (2*2^468)^3 ≤ 2^1409).trans large_three.le) _ hx (by intro v h;right;omega)
  intro G C hb ho
  have h₀ := start_bridge hp₀ ho (by omega : 4≤q) hr.one_lt he hb
  have line1 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<3) (by decide) (by decide) h₀
  have line2 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<5) (by decide) (by decide) line1
  exact line2

theorem price_5 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (hq₀ : 500≤q) (hn : 125000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^731*common p q r < cost p q r := by
  have hx : 100000*Mid.left q 17≤6100*q := by unfold Mid.left;omega
  apply odd_price hp hq hr hp₀ he hv (k:=5) (by decide : 1<4934930) (by decide : 0<9) (by decide)
    ((by decide : (2*2^731)^5 ≤ 2^3663).trans large_nine.le) _ hx (by intro v h;left;omega)
  intro G C hb ho
  have h₀ := start_bridge hp₀ ho (by omega : 4≤q) hr.one_lt he hb
  have line1 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<3) (by decide) (by decide) h₀
  have line2 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<5) (by decide) (by decide) line1
  have line3 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<9) (by decide) (by decide) line2
  have line4 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<17) (by decide) (by decide) line3
  exact line4

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.price_3
#print axioms A211384Short.Odd17.price_5
