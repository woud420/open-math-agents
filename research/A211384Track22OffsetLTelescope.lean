import A211384Track22OffsetLPriceStep

/-!
# Telescoping the propagated upper price for a polynomial quotient bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem OffsetFlat.price_total (h : OffsetFlat z w) (hn : Prior n)
    (hz : 3≤z) (ht : 1<t) (ho : ¬2∣t) (hk : t=k*z+1)
    (hb : 3*t*z≤b) (hw : 576*b^5≤w) (hl : w*z<n)
    (hs : Q 3 z * (a t-a (t-1)) ≤ a (t-1)) (hi : t+i≤3*t) :
    Q 3 z * (a ((t+i)*z)-a (t*z)) ≤ i*a (3*t*z) := by
  induction i with
  | zero => rw [Nat.zero_mul,Nat.add_zero,Nat.sub_self,Nat.mul_zero];exact Nat.le_refl _
  | succ i ih =>
    have hv := ih (by omega)
    have hh := h.price_step hn hz ht ho hk hb hw hl hs (by omega : t≤t+i) (by omega)
    have hu := term_mono (Nat.mul_le_mul_right z (by omega : t+i+1≤3*t))
    rw [Nat.mul_sub] at hh hv
    rw [Nat.succ_mul,Nat.mul_sub,show t+(i+1)=t+i+1 by omega]
    omega

theorem OffsetFlat.price_bound (h : OffsetFlat z w) (hn : Prior n)
    (hz : 3≤z) (ht : 1<t) (ho : ¬2∣t) (hk : t=k*z+1)
    (hb : 3*t*z≤b) (hw : 576*b^5≤w) (hl : w*z<n)
    (hs : Q 3 z * (a t-a (t-1)) ≤ a (t-1)) : Q 3 z≤2*t+1 := by
  have hv := h.price_total hn hz ht ho hk hb hw hl hs (by omega : t+2*t≤3*t)
  rw [show t+2*t=3*t by omega,Nat.mul_sub] at hv
  have hx := Nat.le_mul_of_pos_right (3*t) (by omega : 0<z)
  have hh := Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1≤5)
  rw [Nat.pow_one] at hh
  have hu := (h t (by omega) ho (by omega)).2
  have he : Q 3 z*a (t*z)=a (3*t*z) := by rw [←hu,quot,Nat.mul_assoc]
  rw [he] at hv
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<3*t*z))
  rw [Nat.add_mul,Nat.one_mul]
  omega

end A211384Rounding
#print axioms A211384Rounding.OffsetFlat.price_total
#print axioms A211384Rounding.OffsetFlat.price_bound
