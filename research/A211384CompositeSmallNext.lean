import A211384CompositeTwice

/-!
# Composite cofactor in the smaller Pell option

For q=2p−1, the index 2p+1 divides pq−1. Writing a(2p+1)=6X+D,
we see that 6X+D divides 54B=(6X−6)*(12X−3)².
Reduction modulo 6X+D thus gives a cubic bound for X in D.
Even the jump at this necessarily composite index is large.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000

variable {p q X Y D : ℕ}

theorem small_next_div (hx : X=Y+1)
    (hd : 6*X+D∣Y*(4*Y+3)^2) :
    6*X+D∣(6+D)*(3+2*D)^2 := by
  let N := 6*X+D
  have h₀ : N∣(6*Y)*(3*(4*Y+3))^2 := by
    rw [show (6*Y)*(3*(4*Y+3))^2=54*(Y*(4*Y+3)^2) by ring]
    exact dvd_mul_of_dvd_right hd _
  have h₁ : N∣6*Y+(6+D) := by
    rw [show 6*Y+(6+D)=N by unfold N;omega]
  have h₂ : N∣3*(4*Y+3)+(3+2*D) := by
    rw [show 3*(4*Y+3)+(3+2*D)=2*N by unfold N;omega]
    exact dvd_mul_left ..
  let z := 3*(4*Y+3)
  let w := 3+2*D
  have h₃ : N∣(6+D)*z^2 := by
    apply (Nat.dvd_add_right h₀).mp
    change N∣6*Y*z^2+(6+D)*z^2
    rw [←add_mul]
    exact dvd_mul_of_dvd_left h₁ _
  have h₄ : N∣(6+D)*(z*w) := by
    apply (Nat.dvd_add_right h₃).mp
    rw [sq,←mul_add,←mul_add]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₂ _) _
  apply (Nat.dvd_add_right h₄).mp
  change N∣(6+D)*(z*w)+(6+D)*w^2
  rw [sq,←mul_add,←add_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h₂ _) _

theorem small_next (hp : p.Prime) (hp₀ : 3≤p)
    (hq : q=2*p-1) (hE : a (2*p)=6*a p)
    (hA : a (p*q)=a p*(4*a (p-1)+1)^2)
    (hu : a (p*q)=a (p*q-1)+1) :
    a p ≤ 30*(a (2*p+1)-a (2*p))^3 := by
  have hx := OMA.A211384.prime_increment p hp₀ hp
  have h₀ : 2*p+1∣p*q-1 := by
    refine ⟨p-1,?_⟩
    rw [hq,Nat.mul_sub,mul_one,Nat.mul_sub,mul_one]
    have h₁ : p*(2*p)=(2*p+1)*p-p := by rw [add_mul,one_mul,mul_comm p];omega
    rw [h₁]
    omega
  have hB : a (p*q-1)=a (p-1)*(4*a (p-1)+3)^2 := by
    have h₀ : a p*(4*a (p-1)+1)^2=a (p-1)*(4*a (p-1)+3)^2+1 := by rw [hx];ring
    omega
  have hd := term_dvd h₀
  rw [hB] at hd
  let D := a (2*p+1)-a (2*p)
  have hD : 1≤D := Nat.sub_pos_of_lt (increasing (Nat.lt_succ_self _))
  have h₁ : a (2*p+1)=6*a p+D := by unfold D;omega
  rw [h₁] at hd
  have h₂ := Nat.le_of_dvd (by positivity) (small_next_div hx hd)
  have h₃ := Nat.mul_le_mul (show 6+D≤7*D by omega)
    (Nat.pow_le_pow_left (show 3+2*D≤5*D by omega) 2)
  change a p≤30*D^3
  nlinarith only [h₂,h₃,hD,pow_pos (by omega : 0<D) 3]

end A211384Composite

#print axioms A211384Composite.small_next
