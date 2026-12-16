import A211384Odd17Round

/-!
# The growth needed to pay for two intervals
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

set_option exponentiation.threshold 1500

namespace Odd17
open A211384GrowthTriple A211384Short.Triple
variable {p q r n m x y z t k u v d N G C B : ℕ}

theorem twice (_hu : 0<u) (hg : 0<G) (hb : G^2*a v ≤ (2*C)^2*a u)
    (hh : 2^(2*(k+1))*a u < a v) : 2^k*G < C := by
  by_contra! h
  have ht := Nat.mul_lt_mul_of_pos_left hh (pow_pos hg 2)
  have hs := Nat.mul_le_mul_right (a u) (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) 2)
  apply (ht.trans_le hb).not_ge
  refine hs.trans_eq ?_
  rw [mul_comm 2 (k+1),pow_mul,pow_succ']
  ring

theorem odd_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hp₀ : 5≤p) (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2)
    (hf : ∀ u v : ℕ, p*q*r≤5*u → 301*u≤100*v → v<2*(p*q*r) →
       2^(2*(k+1))*a u < a v) : 2^k*common p q r<cost p q r := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have ho' : ¬2∣p := by have := hp.eq_two_or_odd;omega
  obtain ⟨u,v,hu,hw,hl,hb⟩ := span hp₀ ho' (middle_size hp hq hr ho hv he)
    (all_pair_size hp hq hr ho hv he) hr.one_lt he (charge hp hq hr he (by omega) hv)
  exact twice (by omega) (common_pos hp.pos _ hr.pos) hb (hf u v hu hw hl)

theorem first_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hp₀ : 5≤p) (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^209*common p q r < cost p q r := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  apply odd_cost hp hq hr ho hp₀ he hv
  intro u v hu hw hl
  exact rounded he hw hl (by decide : 400≤400000) (by omega) (fun _ => triple_seed)

theorem product_size (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hg : 2^k*common p q r < cost p q r) (ht : t≤2500000) (ht' : 0<t)
    (hi : table5 t≤2^k*table5 97) (hs : 97≤q) : t<p*q := by
  have hq' := increasing.monotone hs
  have hq₀ := pos q hq.pos
  have h₁ := Nat.le_of_dvd (Nat.lcm_pos (pos _ hp.pos) hq₀) (Nat.dvd_lcm_right ..)
  have h₂ := (Nat.le_mul_of_pos_right (2^k) (common_pos hp.pos q hr.pos)).trans_lt
    (hg.trans_le (cost_le hp.pos hq.pos r))
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂ (Nat.lcm_pos (pos _ hp.pos) hq₀)
  rw [expense_eq hp.pos hq.pos,mul_comm _ (2^k)] at h₃
  rw [table_eq _ ht' ht,table_eq 97 (by decide) (by decide)] at hi
  exact increasing.lt_iff_lt.mp (hi.trans_lt
    ((Nat.mul_le_mul_left _ (hq'.trans h₁)).trans_lt h₃))

theorem first_size (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hp₀ : 5≤p) (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    55000<p*q :=
  product_size hp hq hr (first_cost hp hq hr ho hp₀ he hv)
    (by decide) (by decide) (by decide +kernel) (middle_size hp hq hr ho hv he)

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.first_cost
#print axioms A211384Short.Odd17.first_size
