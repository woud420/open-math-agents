import A211384Reflect19Adjacent

/-!
# Spacing from an earlier common multiple on the two sides of a unit step

If p<q are primes on opposite sides and p−1,q−1 have a common
multiple before both, then D, the difference of the quotients at
p and q, controls the full interval of values between p and q.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

theorem lcm_lower (hx : 0<X) (hxy : X<Y) (ht : X∣t) (ht' : Y∣t)
    (hs : 0<t) (h : t<(Y+1)*V) : X≤X.gcd Y * V := by
  have hg := Nat.gcd_pos_of_pos_left Y hx
  have hd := Nat.gcd_dvd_left X Y
  by_contra! h'
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h') (Nat.dvd_sub hd (dvd_mul_right ..))
  have h₂ := Nat.le_of_dvd hs (Nat.lcm_dvd ht ht')
  have h₃ := Nat.mul_le_mul_left (X.gcd Y) h₂
  rw [Nat.gcd_mul_lcm] at h₃
  have h₄ := Nat.mul_le_mul_right Y (show X.gcd Y*V+X.gcd Y≤X by omega)
  rw [add_mul,mul_assoc] at h₄
  have h₅ := Nat.le_mul_of_pos_left V hg
  have h₆ := Nat.mul_lt_mul_left hg |>.mpr (show t<V*Y+Y by rw [add_mul,one_mul,mul_comm Y V] at h;omega)
  rw [mul_add] at h₆
  omega

theorem lower_scaled (hx : 0<X) (_hxy : X<Y) (ht : X∣t) (ht' : Y∣t)
    (hs : 0<t) (h : A*t<(Y+1)*V) :
    A*(X*Y)< X.gcd Y * ((Y+1)*V) := by
  have h₀ := Nat.le_of_dvd hs (Nat.lcm_dvd ht ht')
  have h₁ := Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left A h₀).trans_lt h)
    (Nat.gcd_pos_of_pos_left Y hx)
  rw [mul_left_comm,Nat.gcd_mul_lcm] at h₁
  exact h₁

theorem forward_gap (hx : 0<X) (hy : X<Y) (he : (X+1)*U=(Y+1)*V+1)
    (hl : X ≤ X.gcd Y * V) (hd : X.gcd Y+V+1≤U) :
    Y-X < (U-V)^2 := by
  let D := U-V
  have h₀ : X.gcd Y<D := by unfold D;omega
  have h₁ : (Y-X)*V=(X+1)*D-1 := by
    unfold D
    rw [Nat.sub_mul,Nat.mul_sub,he,add_mul,one_mul,add_mul,one_mul]
    omega
  have h₂ := Nat.mul_le_mul_left (Y-X) hl
  rw [mul_left_comm,h₁,Nat.mul_sub,mul_one] at h₂
  have h₃ := Nat.mul_le_mul_right D (Nat.le_of_dvd hx (Nat.gcd_dvd_left X Y))
  have h₄ := Nat.mul_le_mul_right (X*D) h₀
  rw [Nat.succ_mul] at h₄
  rw [add_mul,one_mul,mul_add] at h₂
  have h₅ := Nat.gcd_pos_of_pos_left Y hx
  have := Nat.mul_pos hx (Nat.sub_pos_of_lt hy)
  have := Nat.mul_pos (Nat.sub_pos_of_lt hy) hx
  exact Nat.lt_of_mul_lt_mul_right (a:=X) (b:=Y-X) (c:=D^2)
    (by rw [sq,show D*D*X=D*(X*D) by ring];omega)

theorem reverse_gap (hx : 0<X) (he : (Y+1)*V=(X+1)*U+1)
    (hl : X ≤ X.gcd Y * V) (hd : X.gcd Y+V≤U+1) (hu : V≤U) :
    Y-X ≤ (U-V+1)^2 := by
  let D := U-V
  have h₀ : X.gcd Y≤D+1 := by unfold D;omega
  have h₁ : (Y-X)*V=(X+1)*D+1 := by
    unfold D
    have h₁' := Nat.mul_le_mul_left (X+1) hu
    rw [Nat.sub_mul,Nat.mul_sub,add_mul,one_mul,add_mul,one_mul]
    rw [add_mul,one_mul,add_mul,one_mul] at he
    rw [add_mul,one_mul,add_mul,one_mul] at h₁'
    omega
  have h₂ := Nat.mul_le_mul_left (Y-X) hl
  rw [mul_left_comm,h₁,add_mul,one_mul,mul_add,mul_add,mul_one] at h₂
  have h₃ := Nat.mul_le_mul_right D (Nat.le_of_dvd hx (Nat.gcd_dvd_left X Y))
  have h₄ := Nat.mul_le_mul_right (X*D) h₀
  rw [Nat.succ_mul] at h₄
  have h₅ := Nat.le_of_dvd hx (Nat.gcd_dvd_left X Y)
  exact Nat.le_of_mul_le_mul_right (a:=Y-X) (b:=(D+1)^2) (c:=X)
    (by rw [show (D+1)^2*X=D*(X*D)+2*(X*D)+X by ring];omega) hx

end A211384Direct20
#print axioms A211384Direct20.forward_gap
#print axioms A211384Direct20.reverse_gap
