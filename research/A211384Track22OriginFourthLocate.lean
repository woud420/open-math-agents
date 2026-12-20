import A211384Track22OriginFourthWindow

/-!
# Locating the integer forced by a one-sided fall
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem FourthClose.window {P K R Y : Nat} (hc : FourthClose P K (K*u) Y)
    (hy : 36≤Y) (hk : 0<K) (hr : 0<R) (hb : P*R<18*m*K*Y) :
    2≤u ∧ u*R<20*m*Y ∧ FourthWindow P K R m u := by
  obtain ⟨ha,_,hl,hu⟩ := hc
  have hw : K*u*R<20*m*K*Y := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Y)
    calc
      _ = K*u*Y*R := by ac_rfl
      _ < P*(Y+4)*R := Nat.mul_lt_mul_of_pos_right hu hr
      _ = P*R*(Y+4) := by ac_rfl
      _ ≤ 18*m*K*Y*(Y+4) := Nat.mul_le_mul_right _ (Nat.le_of_lt hb)
      _ = m*K*Y*(18*(Y+4)) := by ac_rfl
      _ ≤ m*K*Y*(20*Y) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  refine ⟨?_,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hk
    rwa [Nat.mul_comm K 2]
  · apply Nat.lt_of_mul_lt_mul_left (a:=K)
    rw [←Nat.mul_assoc]
    exact Nat.lt_of_lt_of_eq hw (by ac_rfl)
  · apply Nat.lt_of_mul_lt_mul_right (a:=Y)
    have ht := Nat.mul_lt_mul_of_pos_right hu hr
    rw [Nat.mul_right_comm, Nat.mul_right_comm P,Nat.mul_add] at ht
    rw [Nat.add_mul,show 72*m*K*Y=18*m*K*Y*4 by
      rw [show 72=18*4 by decide]; ac_rfl]
    omega
  apply Nat.lt_of_mul_lt_mul_right (a:=Y)
  have ht := Nat.mul_lt_mul_of_pos_right hl hr
  rw [Nat.mul_right_comm, Nat.mul_right_comm (K*u), Nat.mul_add] at ht
  rw [Nat.add_mul,show 72*m*K*Y=72*(m*K*Y) by ac_rfl]
  rw [show 20*m*K*Y=20*(m*K*Y) by ac_rfl] at hw
  omega

end A211384Rounding
#print axioms A211384Rounding.FourthClose.window
