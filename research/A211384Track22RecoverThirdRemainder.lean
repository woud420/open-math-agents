import A211384Track22RecoverThirdBlock

/-!
# The exact positive remainder in the ratio at the previous base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem third_remainder {f : ℕ} (hb : b+3 ≤ u) (hc : b < c)
    (hf : f+3=2*u) (hi : f < t) (he : c*f=t*b) :
    2*(c-b) < t-f ∧ (t-f-2*(c-b))*f = (t-f)*(2*(u-b)-3) ∧
    2*u ≤ (t-f)*(2*(u-b)-3)+3 := by
  have h₁ : (c-b)*f=(t-f)*b := by
    rw [Nat.sub_mul,Nat.sub_mul,he,Nat.mul_comm b]
  have h₂ := Nat.mul_lt_mul_of_pos_left (show 2*b < f by omega)
    (by omega : 0 < c-b)
  rw [h₁,←Nat.mul_assoc] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₂
  have ha : (t-f-2*(c-b))*f=(t-f)*(2*(u-b)-3) := by
    rw [show 2*(u-b)-3=f-2*b by omega,Nat.sub_mul,Nat.mul_sub (t-f) f,Nat.mul_assoc 2,h₁,
      Nat.mul_left_comm (t-f) 2]
  have hh := Nat.le_mul_of_pos_left f (by omega : 0 < t-f-2*(c-b))
  rw [ha] at hh
  exact ⟨by omega,ha,by omega⟩

theorem third_threshold
    (hg : 2*u ≤ t*(2*(u-b)-3)+3)
    (hd : 512 ≤ u-b) (hs : u+3 ≤ 2*((u-b)^2)) :
    u ≤ (t+4)*(u-b-3) := by
  generalize (u-b) = d at *
  have hi := Nat.sub_add_cancel (show 3 ≤ 2*d by omega)
  have hj := Nat.sub_add_cancel (show 3 ≤ d by omega)
  by_cases ht : 5*t ≤ 12*d
  · nlinarith only [congrArg (t*·) hi,congrArg ((t+4)*·) hj,ht,hg,hd]
  nlinarith only [congrArg ((t+4)*·) hj,hs,hd,
    Nat.mul_le_mul_right (d-3) (show 12*d ≤ 5*t by omega),congrArg (d*·) hj]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.third_remainder
#print axioms A211384Rounding.LastFall.third_threshold
