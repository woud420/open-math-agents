import A211384MidOddMore
import A211384MidLargeRow

/-!
# Chains with odd multipliers above a fixed lower bound
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {d t b s c : ℕ}

set_option exponentiation.threshold 30000

theorem odd_189 : 2^14442 < mult 189 4862000 :=
  partial_block (xs:=[4914000,4641000,4504500,4158000,3978000,3927000,3861000,3646500,3366000,3213000,
      3094000,3003000,2983500,2618000,2574000,2524500,2450448,2386800,2356200,2297295,
      2187900,2162160,2142000,2127125,2088450,2042040,2019600,2002000,1856400,1837836,
      1801800,1767150,1750320,1740375,1701700,1670760,1640925,1570800,1544400,1531530,
      1472625,1458600,1413720,1392300,1361360,1351350,1312740,1285200,1276275,1201200,
      1113840,1050192,942480,918000,668304,565488])
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)


theorem odd_cost_1443 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (hq₀ : 1500≤q) (hn : 3480000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1443*common p q r < cost p q r := by
  have hx : 100000*left q 373≤335*q := by unfold left;omega
  have hy : 100000*4862000≤140*(p*q*r) := by omega
  apply to_cost_odd hp hq hr hp₀ he hv (k:=10) (by decide : 1<4862000) (by decide : 0<189) (by decide)
    ((by decide : (2*2^1443)^10 ≤ 2^14442).trans odd_189.le) _ hx hy (by decide)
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
  have line5 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<33) (by decide) (by decide) line4
  have line6 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<63) (by decide) (by decide) line5
  have line7 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<119) (by decide) (by decide) line6
  have line8 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<217) (by decide) (by decide) line7
  have line9 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<373) (by decide) (by decide) line8
  exact line9

end A211384Short.Mid
#print axioms A211384Short.Mid.odd_cost_1443
