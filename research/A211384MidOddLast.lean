import A211384MidOddNext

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

theorem collect_large
    (he : ¬Decrease (2*(p*q*r))) (hg : 0<G)
    (hc : Bridge p q r G C d k)
    (ht : 1<t) (hb : 0<b) (ho' : ¬2∣b)
    (hz : 0<z) (hl : p*left q d*r≤z*t)
    (hs : b*(z*t) ≤ 98*(p*q*r)/100) :
    G^k * mult b t < C^k := by
  obtain ⟨v,hv,hu,hm⟩ := hc
  let u := p*left q d*r
  have hx : 0<p*q*r := Nat.pos_of_ne_zero (by intro h;rw [h] at hu;omega)
  have h₂ : b*(z*t)<v := hs.trans_lt (by omega)
  have h₃ := mono_product he hb ht hz (.inl ho') (by rw [mul_assoc];exact h₂.trans hu)
  have h₄ := Nat.mul_le_mul h₃ (increasing.monotone hl)
  rw [←mult_eq] at h₄
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (h₄.trans_lt (increasing h₂)) (pow_pos hg _)).trans_le hm

theorem odd_cost_1783 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 101≤p) (hq₀ : 1641≤q) (hn : 3570000000≤p*q*r)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1783*common p q r < cost p q r := by
  have hx : 547*left q 800≤q := by unfold left;omega
  have hl : 547*(p*left q 800*r) ≤ p*q*r := by
    convert Nat.mul_le_mul_right r (Nat.mul_le_mul_left p hx) using 1
    ring
  have hz : ∃ z : ℕ, 0<z ∧ p*left q 800*r ≤ z*4890600 ∧
      357*(z*4890600)≤98*(p*q*r)/100 := by
    by_cases hh : p*q*r ≤ 5349500000
    · exact ⟨2,by omega⟩
    by_cases hj : p*q*r ≤ 7335900000
    · exact ⟨3,by omega⟩
    refine ⟨(p*left q 800*r)/4890600+1,?_⟩
    omega
  have h₀ := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have ho : ¬2∣p := by have := hp.eq_two_or_odd;omega
  have hb := charge hp hq hr he (by omega) hv
  have first := start_bridge hp₀ ho (by omega : 4≤q) hr.one_lt he hb
  have line1 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<3) (by decide) (by decide) first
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
  have line10 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<588) (by decide) (by decide) line9
  have line11 := advance_bridge hp₀ ho hq₀ hr.one_lt he hb
    (by decide) (by decide : 0<800) (by decide) (by decide) line10
  obtain ⟨z,hz₁,hz₂,hz₃⟩ := hz
  have hs := collect_large he (common_pos hp.pos q hr.pos)
    line11 (by decide : 1<4890600) (by decide : 0<357) (by decide) hz₁ hz₂ hz₃
  have hi := ((by decide : (2*2^1783)^12 ≤ 2^21410).trans large_357.le)
  have ha := Nat.mul_le_mul_left (common p q r^12) hi
  by_contra! hc
  have hu := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hc) 12
  rw [←mul_assoc 2 (2^1783),mul_pow (2*2^1783),mul_comm ((2*2^1783)^12)] at hu
  exact (ha.trans_lt hs).not_ge hu

end A211384Short.Mid
#print axioms A211384Short.Mid.odd_cost_1783
