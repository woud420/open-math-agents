import A211384Track22FinitePowerBalanceCancellation

/-!
# Two arbitrary divisors on opposite sides of a unit step

Let X=Y+F. Suppose X divides the upper term with quotient
L=YH+r and kX+D divides the lower term with quotient v.
The positive integer T=L−vk is coprime to D. There is no
assumption that Y divides the lower term.
-/

namespace A211384Rounding.PowerLoss

variable {X Y F L H r k D v g : ℕ}

structure Opposite (X Y F L H r k D v : ℕ) : Prop where
  prev : X = Y+F
  jump : 0 < F
  pos : 0 < D
  scale : 0 < k
  split : L = Y*H+r
  step : X*L = v*(k*X+D)+1

theorem Opposite.more (b : Opposite X Y F L H r k D v) : v*k < L := by
  apply Nat.lt_of_mul_lt_mul_left (a:=X)
  rw [b.step, show X*(v*k) = v*(k*X) by ring,Nat.mul_add]
  omega

theorem Opposite.inverse (b : Opposite X Y F L H r k D v) :
    X*(L-v*k) = v*D+1 := by
  rw [Nat.mul_sub,b.step,Nat.mul_add,show X*(v*k) = v*(k*X) by ring]
  omega

theorem Opposite.coprime (b : Opposite X Y F L H r k D v) :
    Nat.Coprime D (L-v*k) := by
  have ht : Nat.Coprime (v*D) (X*(L-v*k)) := by
    rw [b.inverse,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  exact ht.of_dvd (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)

theorem Opposite.factor (b : Opposite X Y F L H r k D v) :
    (k*X+D)*(L-v*k) = L*D+k := by
  calc
    _ = k*(X*(L-v*k))+D*(L-v*k) := by ring
    _ = (v*k+(L-v*k))*D+k := by rw [b.inverse];ring
    _ = _ := by rw [Nat.add_sub_of_le b.more.le]

theorem Opposite.cross (b : Opposite X Y F L H r k D v) :
    H*D*(D+k*F) + (k*X+D)*(k*(L-v*k)) =
      k*(D*r+k) + (k*X+D)*(H*D) := by
  rw [show (k*X+D)*(k*(L-v*k)) = k*((k*X+D)*(L-v*k)) by ring,b.factor]
  rw [b.split,b.prev]
  ring

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.Opposite.cross
