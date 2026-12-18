import A211384Track21GcdJoint

/-!
# Common factors at the three earlier indices pqt, prt, qrt
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}

theorem gcd_pairBase (hp : 0<p) (hq : 0<q) (hr : 0<r) (ht : 0<t) :
    (a (p*q*t)).gcd (pairBase p q (r*t)) =
    (factorG r q (p*t)*a (p*t)).lcm (factorG r p (q*t)*a (q*t)) := by
  have hd (x y n : ℕ) (hx : 0<x) (hy : 0<y) (hn : 0<n) :
      n.gcd (x.lcm y)=(x.gcd n).lcm (y.gcd n) := by
    have hl := Nat.lcm_pos hx hy
    have hg := Nat.gcd_pos_of_pos_left n hx
    have hg' := Nat.gcd_pos_of_pos_left n hy
    apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ hn).ne'
      (Nat.lcm_pos hg hg').ne'
    intro i
    rw [Nat.factorization_gcd hn.ne' hl.ne',Nat.factorization_lcm hx.ne' hy.ne',
      Nat.factorization_lcm hg.ne' hg'.ne',Nat.factorization_gcd hx.ne' hn.ne',
      Nat.factorization_gcd hy.ne' hn.ne']
    change min _ (max _ _) = max (min _ _) (min _ _)
    omega
  rw [pairBase,hd _ _ _ (pos _ (Nat.mul_pos hp (Nat.mul_pos hr ht)))
    (pos _ (Nat.mul_pos hq (Nat.mul_pos hr ht))) (pos _ (Nat.mul_pos (Nat.mul_pos hp hq) ht))]
  have ident (v w : ℕ) :
      (a (v*(r*t))).gcd (a (v*w*t))=factorG r w (v*t)*a (v*t) := by
    rw [mul_left_comm v r,mul_comm v w,mul_assoc w v,mult_eq r,mult_eq w,
      Nat.gcd_mul_right,factorG]
  rw [ident p q,mul_comm p q,ident q p]

theorem pair_gcd (p q t : ℕ) :
    (a (p*t)).gcd (a (q*t))=factorG p q t*a t := by
  rw [mult_eq p t,mult_eq q t,Nat.gcd_mul_right,factorG]

theorem pairBase_product (p q t : ℕ) :
    factorG p q t*a t*pairBase p q t=a (p*t)*a (q*t) := by
  rw [←pair_gcd,pairBase,Nat.gcd_mul_lcm]

theorem pair_gcd_pos (hp : 0<p) (_hq : 0<q) (ht : 0<t) : 0<factorG p q t := by
  have h := Nat.gcd_pos_of_pos_left (a (q*t)) (pos _ (Nat.mul_pos hp ht))
  rw [pair_gcd] at h
  exact Nat.pos_of_mul_pos_right h

end A211384Track20
#print axioms A211384Track20.gcd_pairBase
#print axioms A211384Track20.pairBase_product
