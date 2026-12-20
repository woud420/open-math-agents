import A211384Track22FiniteFourDel

/-!
# A single bound from the product of two deletion estimates
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem FourOddSupport.consecutive (hc : FourOddSupport p r s t x)
    (hp : 1<p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m)
    (he : a (2*x)=modulus (2*x)) (hf : a (2*(2*x))=modulus (2*(2*x))) :
    a (2*(2*x))*(a i*a j*a k*a m)≤a x*(a (4*i)*a (4*j)*a (4*k)*a (4*m)) := by
  have ha := hc.cost hp hr hs ht hx hi hj hk hm he
  have hb := hc.double.cost hp hr hs ht (by omega) (i:=2*i) (j:=2*j) (k:=2*k) (m:=2*m)
    (by rw [hi,Nat.mul_left_comm]) (by rw [hj,Nat.mul_left_comm])
    (by rw [hk,Nat.mul_left_comm]) (by rw [hm,Nat.mul_left_comm]) hf
  rw [←quot 2 (2*x),←quot 2 x,
    show 4*i=2*(2*i) by omega,show 4*j=2*(2*j) by omega,
    show 4*k=2*(2*k) by omega,show 4*m=2*(2*m) by omega,
    ←quot 2 (2*i),←quot 2 (2*j),←quot 2 (2*k),←quot 2 (2*m),
    ←quot 2 i,←quot 2 j,←quot 2 k,←quot 2 m]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (a x*(a i*a j*a k*a m)) (Nat.mul_le_mul ha hb))
    (Nat.le_of_eq (by ac_rfl)))

def FourLimit (x i j k m : Nat) :=
  a (4*i)*a (4*j)*a (4*k)*a (4*m)≤a (2*x-1)^2*(a i*a j)

theorem FourOddSupport.upper (hc : FourOddSupport p r s t x)
    (hp : 1<p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m)
    (he : a (2*x)=modulus (2*x)) (hf : a (2*(2*x))=modulus (2*(2*x)))
    (hu : FourLimit x i j k m) :
    a (2*(2*x))*(a k*a m)≤a (2*x-1)^3 := by
  have ha := hc.consecutive hp hr hs ht hx hi hj hk hm he hf
  have hi' := Nat.pos_of_mul_pos_left (hi ▸ hx : 0<p*i)
  have hj' := Nat.pos_of_mul_pos_left (hj ▸ hx : 0<r*j)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive hi') (positive hj'))
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_trans
    (Nat.mul_le_mul (term_mono (by omega : x≤2*x-1)) hu) (Nat.le_of_eq (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.FourOddSupport.consecutive
#print axioms A211384Rounding.FourOddSupport.upper
