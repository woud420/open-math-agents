import A211384Track22OriginSplit
import A211384Track22InterpWindow

/-!
# A quadratic lower bound on the endpoint times the top multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slot_payment (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    slots p q z*a (z-1)^2<4*multiplier (p*q*z)*a z := by
  have hy := step_base_size hz
  rcases h.origin_count hz hs hf (by omega : 0<a (z-1)/2) (by omega) with
    ⟨_,_⟩|⟨v,_,hc,ha⟩
  · omega
  have ht := origin_high_aux (by omega) hh hc
  have he : a (z-1)^2≤4*(2*v*(a (z-1)+2)) := by
    rw [Nat.pow_two,←Nat.mul_assoc 4,←Nat.mul_assoc 4]
    exact Nat.mul_le_mul ht (by omega)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ he)
    (by rw [Nat.mul_left_comm, Nat.mul_assoc 4 (multiplier ..)]
        exact Nat.mul_lt_mul_of_pos_left ha (by decide))

theorem Peak.slot_endpoint (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hk : 0<k)
    (hi : k*a z≤Q p (q*z)*a (z-1)) :
    k*(a (z-1)-1)*a (z-1)<8*multiplier (p*q*z)*Q p (q*z) := by
  have hu := Nat.mul_lt_mul_of_pos_left (h.slot_payment hz hs hf hh)
    (by omega : 0<2*k)
  rw [Nat.pow_two] at hu
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  refine Nat.lt_of_le_of_lt ?_ (Nat.lt_of_lt_of_le hu ?_)
  · rw [Nat.mul_assoc _ (a (z-1)),←Nat.mul_assoc (2*k),Nat.mul_comm 2 k,
      Nat.mul_assoc k 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  rw [show 2*k*(4*multiplier (p*q*z)*a z)=8*multiplier (p*q*z)*(k*a z) by
    rw [show 8=2*4 by decide];ac_rfl, Nat.mul_assoc (8*_) (Q ..)]
  exact Nat.mul_le_mul_left _ hi

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_payment
#print axioms A211384Rounding.Peak.slot_endpoint
