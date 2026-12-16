import A211384MidOddCosts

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

theorem odd_231 : 2^15077 < mult 231 4446000 :=
  partial_block (xs:=[4914000,4504500,4389000,4158000,4075500,3861000,3762000,3591000,3458000,3334500,
      3003000,2926000,2821500,2717000,2593500,2574000,2445300,2394000,2377375,2334150,
      2282280,2257200,2162160,2074800,2054052,2002000,1975050,1956240,1945125,1901900,
      1867320,1833975,1801800,1755600,1711710,1645875,1630200,1580040,1556100,1544400,
      1521520,1467180,1436400,1426425,1369368,1351350,1333800,1316700,1244880,1201200,
      1173744,1086800,1053360,1026000,912912,746928,632016,533520])
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)


theorem odd_cost_1369 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (hq₀ : 1379≤q) (hn : 2620000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1369*common p q r < cost p q r := by
  have hx : 100000*left q 567≤249*q := by unfold left;omega
  have hy : 100000*4446000≤170*(p*q*r) := by omega
  apply to_cost_odd hp hq hr hp₀ he hv (k:=11) (by decide : 1<4446000) (by decide : 0<231) (by decide)
    ((by decide : (2*2^1369)^11 ≤ 2^15077).trans odd_231.le) _ hx hy (by decide)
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
    (by decide) (by decide : 0<118) (by decide) (by decide) line6
  have line8 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<214) (by decide) (by decide) line7
  have line9 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<364) (by decide) (by decide) line8
  have line10 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<567) (by decide) (by decide) line9
  exact line10

end A211384Short.Mid
#print axioms A211384Short.Mid.odd_cost_1369
