import A211384MidOddRows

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

theorem odd_cost_964 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (hq₀ : 800≤q) (hn : 500000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^964*common p q r < cost p q r := by
  have hx : 100000*left q 60≤1792*q := by unfold left;omega
  have hy : 100000*4914000≤983*(p*q*r) := by omega
  apply to_cost_odd hp hq hr hp₀ he hv (k:=7) (by decide : 1<4914000) (by decide : 0<33) (by decide)
    ((by decide : (2*2^964)^7 ≤ 2^6761).trans odd_33.le) _ hx hy (by decide)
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
    (by decide) (by decide : 0<32) (by decide) (by decide) line4
  have line6 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<60) (by decide) (by decide) line5
  exact line6

theorem odd_cost_1198 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (hq₀ : 1000≤q) (hn : 1000000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1198*common p q r < cost p q r := by
  have hx : 100000*left q 200≤600*q := by unfold left;omega
  have hy : 100000*4554000≤456*(p*q*r) := by omega
  apply to_cost_odd hp hq hr hp₀ he hv (k:=9) (by decide : 1<4554000) (by decide : 0<91) (by decide)
    ((by decide : (2*2^1198)^9 ≤ 2^10797).trans odd_91.le) _ hx hy (by decide)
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
    (by decide) (by decide : 0<32) (by decide) (by decide) line4
  have line6 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<61) (by decide) (by decide) line5
  have line7 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<113) (by decide) (by decide) line6
  have line8 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<200) (by decide) (by decide) line7
  exact line8

theorem odd_cost_1260 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (hq₀ : 1200≤q) (hn : 1700000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1260*common p q r < cost p q r := by
  have hx : 100000*left q 210≤560*q := by unfold left;omega
  have hy : 100000*4620000≤272*(p*q*r) := by omega
  apply to_cost_odd hp hq hr hp₀ he hv (k:=9) (by decide : 1<4620000) (by decide : 0<117) (by decide)
    ((by decide : (2*2^1260)^9 ≤ 2^11351).trans odd_117.le) _ hx hy (by decide)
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
    (by decide) (by decide : 0<117) (by decide) (by decide) line6
  have line8 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<210) (by decide) (by decide) line7
  exact line8

end A211384Short.Mid
#print axioms A211384Short.Mid.odd_cost_964
#print axioms A211384Short.Mid.odd_cost_1198
#print axioms A211384Short.Mid.odd_cost_1260
