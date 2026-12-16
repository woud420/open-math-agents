import A211384Odd17Bound
import A211384Odd17HighRow

/-!
# A stronger pair bound at the multiplier 600
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {d t b s c : ℕ}

private theorem to_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2)
    (ht : 1<t) (hb : 0<b) (hi : (2*B)^k ≤ mult b t)
    (hm : ∀ G C, Bound (2*(p*q*r)) p q r G C → ¬2∣p → Bridge p q r G C s k)
    (hx : 100000*left q s≤u*q)
    (hy : 100000*(2*t)≤v*(p*q*r))
    (hw : b*(u+v)≤98000) :
    B*common p q r < cost p q r := by
  have ho : ¬2∣p := by have := hp.eq_two_or_odd;omega
  have h₀ := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hs := finish hp₀ hr.one_lt hq.pos he (common_pos hp.pos q hr.pos)
    (hm _ _ (charge hp hq hr he (by omega) hv) ho) ht hb hx hy hw
  have ha := Nat.mul_le_mul_left (common p q r^k) hi
  by_contra! hc
  have hu := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hc) k
  rw [←mul_assoc 2 B,mul_pow (2*B),mul_comm ((2*B)^k)] at hu
  exact (ha.trans_lt hs).not_ge hu

set_option exponentiation.threshold 30000

theorem cost_twelve (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (hq₀ : 2143≤q) (hn : 57100000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2)
    (hm : 2^24754 < mult 600 4849845) :
    2^2061*common p q r < cost p q r := by
  have hx : 100000*left q 1004≤146*q := by unfold left;omega
  have hy : 100000*(2*4849845)≤17*(p*q*r) := by omega
  apply to_cost hp hq hr hp₀ he hv (k:=12) (by decide : 1<4849845) (by decide : 0<600)
    ((by decide : (2*2^2061)^12 ≤ 2^24754).trans hm.le) _ hx hy (by decide)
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
    (by decide) (by decide : 0<64) (by decide) (by decide) line5
  have line7 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<122) (by decide) (by decide) line6
  have line8 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<227) (by decide) (by decide) line7
  have line9 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<404) (by decide) (by decide) line8
  have line10 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<669) (by decide) (by decide) line9
  have line11 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<1004) (by decide) (by decide) line10
  exact line11


theorem beyond_five_million (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (ho : p<q) (hqr : q≤r) (hn : 57100000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    5000000<p*q ∧ 2^2061*common p q r < cost p q r := by
  obtain ⟨_,h₁,_⟩ := Odd17.size_1945 hp hq hr ho hqr he hv
  have hc := cost_twelve hp hq hr hp₀ h₁ hn he hv large_600
  exact ⟨Odd17.extended_size hp hq hr hc (w:=2143)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) h₁,hc⟩

end A211384Short.Mid
#print axioms A211384Short.Mid.beyond_five_million
