import A211384Track22OrbitJunction

/-!
# Removing the unknown upper quotient from a short crossing test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_cost (hq : IsPrime q) (hr : 3≤q)
    (hl : 2*d=t*q+1) (he : 2*x=t*(q-1)) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 x≤Q 2 d) (hv : Q t q≤Q t (q-1)) :
    (Q 2 d*(a d-a x)-1)*a (q-1) ≤ Q 2 d*a x := by
  have hf := orbit_junction_bound hq hr hl he hs hu hv
  have ha := Nat.mul_le_mul_right (a (q-1))
    (show Q 2 d*(a d-a x)-1 ≤ Q t (q-1) by omega)
  rw [quot,←he,←quot 2 x] at ha
  exact Nat.le_trans ha (Nat.mul_le_mul_right _ hu)

theorem orbit_junction_margin (hq : IsPrime q) (hr : 3≤q)
    (hl : 2*d=t*q+1) (he : 2*x=t*(q-1)) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 x≤Q 2 d) (hv : Q t q≤Q t (q-1))
    (hb : 2≤b) (hk : b≤Q 2 d) (hm : (b*k-1)*a (q-1)>b*a x) :
    a d-a x<k := by
  have hc := orbit_junction_cost hq hr hl he hs hu hv
  apply Nat.lt_of_not_ge
  intro hh
  have hj := Nat.mul_lt_mul_of_pos_left hm (by omega : 0<Q 2 d)
  have h₀ := Nat.mul_le_mul_left (b*Q 2 d) hh
  have ht : Q 2 d*(b*k-1)≤b*(Q 2 d*(a d-a x)-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.mul_left_comm (Q 2 d),
      ←Nat.mul_assoc b (Q 2 d),←Nat.mul_assoc b (Q 2 d)]
    omega
  rw [Nat.mul_left_comm (Q 2 d) b,←Nat.mul_assoc (Q 2 d)] at hj
  have ha := Nat.mul_le_mul_right (a (q-1)) ht
  rw [Nat.mul_assoc b] at ha
  exact Nat.not_lt_of_ge (Nat.le_trans ha (Nat.mul_le_mul_left b hc)) hj

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_cost
#print axioms A211384Rounding.orbit_junction_margin
