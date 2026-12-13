import A211384ABCPhiAdjacent

/-!
# A common divisor at the two neighbouring indices p²−1 and p²+p

At a maximal square increment, a(p+1) divides both 4XY and XZ.
The small-increment classification at Φ forces a(p+1) to divide 8DX.
In one of the two cases a separate comparison at p³−p forces D=3.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


variable {X Y Z D b P v : ℕ}

theorem joint (hx : 0<X) (hy : 0<Y)
    (hp : P∣4*X*Y) (hp' : P∣X*Z)
    (hh : (D*b=Y ∧ X*(4*Y+1)^2=b*(X*Z)+X) ∨ Z+D=4*Y*D) :
    P∣8*D*X := by
  rcases hh with ⟨hb,h⟩|h
  · have hb₀ := Nat.pos_of_mul_pos_left (show 0<D*b by omega)
    have he : Z=8*D*(2*Y+1) := by
      apply Nat.eq_of_mul_eq_mul_left hb₀
      apply Nat.eq_of_mul_eq_mul_left hx
      rw [show X*(b*(8*D*(2*Y+1)))=8*X*(D*b)*(2*Y+1) by ring,hb]
      nlinarith only [h]
    rw [he,show X*(8*D*(2*Y+1))=4*X*Y*(4*D)+8*D*X by ring] at hp'
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hp _)).mp hp'
  have h₀ : X*Z+X*D=4*X*Y*D := by rw [←mul_add,h];ring
  have h₁ := (Nat.dvd_add_right hp').mp (h₀ ▸ dvd_mul_of_dvd_left hp D)
  rw [mul_assoc,mul_comm D]
  exact dvd_mul_of_dvd_right h₁ _

theorem exceptional (hy : 3≤Y) (h₃ : 3∣D)
    (hb : D*b=4*Y+3) (hz : Z+D=4*Y*D)
    (hdiv : Z∣4*Y*v) (hv : 0<v) (hu : v≤4*Y+2) : D=3 ∧ v=4*Y-1 := by
  have he : Z=(4*Y-1)*D := by rw [Nat.sub_mul,one_mul];omega
  have h₀ : 4*Y-1∣4*Y*v := (show 4*Y-1∣Z by rw [he];exact dvd_mul_right ..).trans hdiv
  have h₁ : 4*Y-1∣v := by
    apply (Nat.dvd_add_right (dvd_mul_right (4*Y-1) v)).mp
    rw [←Nat.succ_mul,show (4*Y-1).succ=4*Y by omega]
    exact h₀
  have h₂ : v=4*Y-1 := by
    obtain ⟨c,hc⟩ := h₁
    have hc₀ := Nat.pos_of_mul_pos_left (show 0<(4*Y-1)*c by omega)
    by_cases h : c=1
    · rw [hc,h,mul_one]
    have := Nat.mul_le_mul_left (4*Y-1) (show 2≤c by omega)
    omega
  rw [he,h₂,mul_comm (4*Y) (4*Y-1)] at hdiv
  have h₄ := Nat.dvd_of_mul_dvd_mul_left (show 0<4*Y-1 by omega) hdiv
  have h₅ : D∣3 := (Nat.dvd_add_right h₄).mp ⟨b,hb.symm⟩
  exact ⟨Nat.dvd_antisymm h₅ h₃,h₂⟩

#print axioms joint
#print axioms exceptional
end A211384Bridge.Phi
