import A211384Offset19Promotion
import A211384Dyn19Rough

/-!
# The stronger short restriction at 128 times a prime
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
open A211384Bit19
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem promote128 (hq : q.Prime) (hv : mult 2 (128*q)=2) (hw : 2< mult 2 (128*q-1))
    (hb : balanced t) (hp : t.Prime) (ht : t%32=11) (hl : 64*q<t) (hu : 5*t<6*(64*q))
    (hd : 2*d∣t-1) (hd' : 1<d) (hd'' : d<1063) :
    ManyBefore (256*q) 100001 := by
  have h := A211384Dyn19.plateau128 hq hv hw
  have hm := h.large
  set m := 64*q
  let r := (3*t-1)/2
  have hr : 2*r=3*t-1 := by unfold r;omega
  have hx := increasing.monotone (show 3*m≤2*r by omega)
  rw [h.thrice] at hx
  by_cases hs : a (4*m)≤6*a r
  · have hh := all_doubles (m:=r) (by norm_num at hm;omega) (by omega) hs (by rw [h.four];omega)
    rw [show 256*q=4*m by unfold m;omega]
    exact hh.before
  have hj : 3< mult 2 r := by
    by_contra! h'
    have hh := Nat.mul_le_mul_right (a r) h'
    rw [←mult_eq] at hh
    rw [h.four] at hs
    omega
  have hy := increasing (show 3*t<4*m by omega)
  rw [h.four] at hy hs
  have ha := increasing hl
  have hz := increasing.monotone (show m≤t-1 by omega)
  have hw' := increasing (show 2*t<4*m by omega)
  rw [h.four] at hw'
  have hv' : mult 3 t<36 :=
    Nat.lt_of_mul_lt_mul_right (show mult 3 t*a t<36*a t by rw [←mult_eq];omega)
  have hx' : mult 2 t<48 :=
    Nat.lt_of_mul_lt_mul_right (show mult 2 t*a t<48*a t by rw [←mult_eq];omega)
  have := (promote hb hp ht hr (by omega) hx' (by omega) hj hd hd' hd'').1
  omega

end A211384Offset19
#print axioms A211384Offset19.promote128
