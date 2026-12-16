import A211384MidShare

/-!
# Short interval obstruction for comparable odd primes
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

theorem pair_shift (hu : u.Prime) (hv : v.Prime) (hw : w.Prime) (ho : u<v)
    (ht : v<2*u) (h : Upper u v w H) (hc : PairChecks u v w B) (hb : 0<B)
    (hw' : ¬2∣w) (he : ¬Decrease (2*(u*v*w))) :
    a (v*v) < (B*H)^2*a (u*v) ∧ a (2*(u*u)) < (B*H)^2*a (u*v) := by
  have hl : w*2*u<2*(u*v*w) := by
    calc
      w*2*u = 2*(u*1*w) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left hv.one_lt hu.pos) hw.pos) (by decide)
  have hm := mono_prime he hw hu.one_lt (by decide : 0<2) (.inl hw') hl
  have hp := pair_change hu hv hw ho ht h hc hb hm
  rw [← mul_assoc ((B*H)^2)] at hp
  have h₁ := increasing.monotone (Nat.mul_le_mul_right v ho.le)
  have h₂ := increasing.monotone
    (show u*v ≤ 2*(u*u) by rw [mul_left_comm];exact Nat.mul_le_mul_left u ht.le)
  constructor
  · exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ h₂).trans_lt hp)
  · rw [mul_comm (a (v*v))] at hp
    exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ h₁).trans_lt hp)

theorem middle_floor (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p<q) (hpr : r<2*p) (hd : mult 2 (p*q*r)=2) : 12000 ≤ q*q := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hd
  by_contra! h
  have hq' : q≤109 := by
    by_contra! hq'
    have : 110*110≤q*q := Nat.mul_le_mul hq' hq'
    omega
  have hn' : p≠108 := by rintro rfl;revert hp;decide
  have hp' : p≤107 := by omega
  have : p*q*r ≤ 107*109*214 :=
    Nat.mul_le_mul (Nat.mul_le_mul hp' hq') (show r≤214 by omega)
  omega

theorem chain (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p<q) (hqr : q<r) (hpr : r<2*p) (hd : mult 2 (p*q*r)=2)
    (h₁ : PairChecks p q r 32) (h₂ : PairChecks p r q 32)
    (h₃ : PairChecks q r p 32) : Decrease (2*(p*q*r)) := by
  by_contra he
  have hm := middle_floor hp hq hr hpq hpr hd
  have hp₀ : p≠2 := by
    rintro rfl
    have : q*q≤4*4 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp' := hp.eq_two_or_odd.resolve_left hp₀
  have hq' := hq.eq_two_or_odd.resolve_left (by have := hp.two_le;omega)
  have hr' := hr.eq_two_or_odd.resolve_left (by have := hp.two_le;omega)
  have hu := top hp hq hr hd he
  have hf := (pair_shift hp hq hr hpq (hqr.trans hpr) hu h₁ (by decide) (by omega) he).2
  have hg := (pair_shift hp hr hq (hpq.trans hqr) hpr hu.swap h₂ (by decide) (by omega)
    (by rwa [mul_right_comm])).1
  have hh := (pair_shift hq hr hp hqr (by omega) hu.flip.swap h₃ (by decide) (by omega)
    (by rwa [mul_right_comm,mul_comm q p])).2
  have hi := increasing.monotone (show p*r≤2*(p*p) by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hpr.le)
  have hj := increasing.monotone (Nat.mul_le_mul_right _ hqr.le : q*r≤r*r)
  have hk := increasing.monotone (Nat.mul_le_mul_right _ hpq.le : p*q≤q*q)
  have ht := hh.trans_le (Nat.mul_le_mul_left _ (hj.trans (hg.le.trans
    (Nat.mul_le_mul_left _ (hi.trans (hf.le.trans (Nat.mul_le_mul_left _ hk)))))))
  have hl : q*q<p*q*r := by
    rw [mul_comm p,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (hqr.trans_le (Nat.le_mul_of_pos_left _ hp.pos)) hq.pos
  have hl' := A211384GrowthTriple.high_double he hm (Nat.mul_lt_mul_of_pos_left hl (by decide))
  rw [mult_eq,←mul_assoc ((32*2)^2),←mul_assoc (((32*2)^2)*((32*2)^2))] at ht
  exact (not_lt_of_ge (Nat.mul_le_mul_right _ hl')) ht

end A211384Short.Mid
#print axioms A211384Short.Mid.pair_shift
#print axioms A211384Short.Mid.middle_floor
#print axioms A211384Short.Mid.chain
