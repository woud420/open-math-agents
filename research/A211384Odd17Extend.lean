import A211384Odd17All
import A211384MidOddMore

/-!
# Extending the pair bound to the entire certified reader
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
set_option exponentiation.threshold 24000

theorem extended_size {w : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hg : 2^k*common p q r < cost p q r) (ht : t≤5000000) (ht' : 0<t)
    (hi : readTerm t≤2^k*table5 w) (ht₀ : readTerm t≠0)
    (hw : 0<w) (hw' : w≤2500000) (hs : w≤q) : t<p*q := by
  have hq' := increasing.monotone hs
  have hq₀ := pos q hq.pos
  have h₁ := Nat.le_of_dvd (Nat.lcm_pos (pos _ hp.pos) hq₀) (Nat.dvd_lcm_right ..)
  have h₂ := (Nat.le_mul_of_pos_right (2^k) (common_pos hp.pos q hr.pos)).trans_lt
    (hg.trans_le (cost_le hp.pos hq.pos r))
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂ (Nat.lcm_pos (pos _ hp.pos) hq₀)
  rw [expense_eq hp.pos hq.pos,mul_comm _ (2^k)] at h₃
  rw [readTerm_eq ht' ht ht₀,table_eq w hw hw'] at hi
  exact increasing.lt_iff_lt.mp (hi.trans_lt
    ((Nat.mul_le_mul_left _ (hq'.trans h₁)).trans_lt h₃))

theorem small_231 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 5≤p) (hq₀ : 19040≤q) (hn : 36252160000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1369*common p q r < cost p q r := by
  have hx : 100000*Mid.left q 430≤240*q := by unfold Mid.left;omega
  have hy : 100000*4446000≤13*(p*q*r) := by omega
  apply Small.to_cost_odd hp hq hr hp₀ he hv (k:=11) (by decide : 1<4446000) (by decide : 0<231) (by decide)
    ((by decide : (2*2^1369)^11 ≤ 2^15077).trans odd_231.le) _ hx hy (by decide)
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
    (by decide) (by decide : 0<250) (by decide) (by decide) line8
  have line10 := Small.advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<430) (by decide) (by decide) line9
  exact line10


theorem raise (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hp₀ : 5≤p) (hqr : q≤r) (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2300000<p*q ∧ 1516≤q ∧ 3486800000<p*q*r := by
  obtain ⟨h₀,h₁,h₂⟩ := three_primes hp hq hr ho hqr he hv
  have h₃ : 2^1369*common p q r < cost p q r := by
    by_cases hh : 101≤p
    · exact odd_cost_1369 hp hq hr hh (by omega) (by omega) he hv
    have hq₀ : 19040≤q := by
      have := Nat.mul_le_mul_right q (show p≤100 by omega)
      omega
    have hn := Nat.mul_le_mul h₀.le (hq₀.trans hqr)
    exact small_231 hp hq hr hp₀ hq₀ (by omega) he hv
  have h₄ : 2300000<p*q := extended_size hp hq hr h₃ (w:=1379) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by omega)
  have h₅ : 1516≤q := threshold ho h₄ (by decide)
  exact ⟨h₄,h₅,(by decide : 3486800000<2300001*1516).trans_le
    (Nat.mul_le_mul h₄ (h₅.trans hqr))⟩

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.extended_size
#print axioms A211384Short.Odd17.small_231
#print axioms A211384Short.Odd17.raise
