import A211384Track22FiniteGreedyOriginReserve

/-!
# Cancelling any common divisor at its actual normalized cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originFee (p q z k c d : Nat) :=
  jointCharge p q z k (jointBase p q z c d)*
    (jointWeak p q z c d*jointWeak q p z c d)

theorem origin_fee_paid (p q z k c d : Nat) :
    jointFee p q z k c d=c*originFee p q z k c d := by
  simp only [jointFee,originFee,jointBase]
  ac_rfl

theorem origin_room_charge (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (he : 16*jointBill z b u d^4≤a (z-1)) (c : Nat) :
    (2*((Nat.lcmUpto b)^(2*z.log2-1)*(u*originFee p q z 202752 c d)))^2≤a (z-1) := by
  let e := jointBase p q z c d
  have h₀ := joint_charge_square (p:=p) (q:=q) (b:=e) h hz hn hj (show 202752=202752 from rfl)
  have h₁ := le_trans h₀ (term_mono (show Nat.sqrt z≤z-1 by have := Nat.sqrt_lt_self hz;omega))
  have h₂ := Nat.mul_le_mul_left u (Nat.mul_le_mul
    (joint_weak_limit (p:=p) (q:=q) (b:=c) (d:=d) (by omega : 0<z))
    (joint_weak_limit (p:=q) (q:=p) (b:=c) (d:=d) (by omega : 0<z)))
  rw [←Nat.mul_assoc u (z^d)] at h₂
  have h₃ := le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left ((Nat.lcmUpto b)^(2*z.log2-1)) h₂) 4)) he
  by_contra! hv
  have hw := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  unfold originFee at hw
  rw [Nat.mul_left_comm u, Nat.mul_left_comm ((Nat.lcmUpto b)^_),
    Nat.mul_comm (jointCharge ..),←Nat.pow_mul,Nat.mul_pow,Nat.mul_pow ((Nat.lcmUpto b)^_ * _),
    ←Nat.mul_assoc,Nat.pow_two (a _)] at hw
  exact Nat.not_lt_of_ge (Nat.mul_le_mul h₃ h₁) hw

theorem origin_room_cost {S J B F G U C : Nat} (hs : 0<S)
    (hc : C*J≤S*U) (hd : S∣B*(C*F*G)) (hh : 0<B*(C*F*G)) :
    J≤B*(U*F)*G := by
  apply Nat.le_of_mul_le_mul_left _ hs
  calc
    _ ≤ B*(C*F*G)*J := Nat.mul_le_mul_right _ (Nat.le_of_dvd hh hd)
    _ = B*((C*J)*F)*G := by ac_rfl
    _ ≤ B*((S*U)*F)*G := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc))
    _ = _ := by ac_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_fee_paid
#print axioms A211384Rounding.origin_room_charge
#print axioms A211384Rounding.origin_room_cost
