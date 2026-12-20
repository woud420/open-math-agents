import A211384Track22OriginFourthTop

/-!
# The previous quotient is either exact or separated by a common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem fourth_approx {P U J Y : Nat} (hy : 20≤Y) (hh : Y<2*(J+1))
    (hl : P*Y<U*(Y+2)) (hu : J*(U*Y)<(J+1)*(P*(Y+1))) :
    P*Y<U*(Y+2) ∧ U*Y<P*(Y+4) := by
  refine ⟨hl,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=J)
  apply Nat.lt_of_lt_of_le hu
  rw [Nat.mul_left_comm _ P,Nat.mul_left_comm J P]
  apply Nat.mul_le_mul_left
  rw [Nat.succ_mul,Nat.mul_add,Nat.mul_add]
  omega

theorem fourth_diff {P U K Y : Nat} (hk : 0<K) (hd : K∣U)
    (hl : P*Y<U*(Y+2)) (hu : U*Y<P*(Y+4)) (hn : U≠P) :
    K*Y<4*residual K P*P := by
  have hv := Nat.gcd_dvd_right K P
  have hw := Nat.dvd_trans (Nat.gcd_dvd_left K P) hd
  have hg : Nat.gcd K P*Y<4*P := by
    rcases Nat.lt_or_ge P U with h|h
    · have hd' := Nat.le_of_dvd (by omega : 0<U-P) (Nat.dvd_sub hw hv)
      have ht := Nat.mul_le_mul_right Y hd'
      have := Nat.mul_le_mul_right Y (Nat.le_of_lt h)
      rw [Nat.sub_mul] at ht
      rw [Nat.mul_add,Nat.mul_comm P 4] at hu
      omega
    have hd' := Nat.le_of_dvd (by omega : 0<P-U) (Nat.dvd_sub hv hw)
    have ht := Nat.mul_le_mul_right Y hd'
    rw [Nat.sub_mul] at ht
    have := Nat.mul_le_mul_right Y h
    rw [Nat.mul_add,Nat.mul_comm U 2] at hl
    omega
  have ht := Nat.mul_lt_mul_of_pos_left hg (Nat.pos_of_dvd_of_pos (residual_dvd K P) hk)
  rwa [←Nat.mul_assoc,residual_mul,Nat.mul_left_comm (residual ..) 4,←Nat.mul_assoc] at ht

end A211384Rounding
#print axioms A211384Rounding.fourth_approx
#print axioms A211384Rounding.fourth_diff
