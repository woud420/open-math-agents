import A211384EdgeFollow

/-!
# Coprimality transfer from a prime predecessor

If 2m−1 is prime then a(2m)=2a(2m−2)+3. For every p dividing m and
r dividing m−1, cancellation of the common factor 3 gives coprime
quotients at 2p and 2r. For a(4m)=2a(2m), the corresponding common
factor at 4p and 4r is exactly 6.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
set_option maxHeartbeats 2000000

theorem prime_gcd {m N : ℕ} (hm : 13≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3)
    (hv : mult 2 (2*m)=2) (hn : 4*m-2<N) (he : ¬Earlier N) :
    Nat.gcd (a (2*m)) (a (2*(m-1)))=3 ∧
      Nat.gcd (a (4*m)) (a (4*(m-1)))=6 := by
  have h₀ := OMA.A211384.prime_increment (2*m-1) (by omega) hp
  rw [show 2*m-1-1=2*(m-1) by omega] at h₀
  have h₁ := (follow hm hp ha hw hn he).1
  have h₂ : a (4*m)=2*a (2*m) := by
    rw [show 4*m=2*(2*m) by omega,mult_eq,hv]
  have h₃ : a (4*(m-1))=3*a (2*(m-1)) := by
    rw [show 4*(m-1)=2*(2*m-2) by omega,mult_eq,h₁,show 2*m-2=2*(m-1) by omega]
  have h₄ := (prime_nine hm hp ha hw).2.2.2
  have h₅ : 3∣a (2*m) := by omega
  have h₆ : 3∣a (2*(m-1)) := by omega
  constructor
  · apply Nat.dvd_antisymm _ (Nat.dvd_gcd h₅ h₆)
    have h := Nat.dvd_sub (Nat.gcd_dvd_left (a (2*m)) (a (2*(m-1))))
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) 2)
    rwa [show a (2*m)-2*a (2*(m-1))=3 by omega] at h
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd
    ((show 6∣a 4 by decide).trans (term_dvd (dvd_mul_right ..)))
    ((show 6∣a 4 by decide).trans (term_dvd (dvd_mul_right ..))))
  let g := Nat.gcd (a (4*m)) (a (4*(m-1)))
  have h₇ : g∣a (4*m) := Nat.gcd_dvd_left ..
  have h₈ : g∣a (4*(m-1)) := Nat.gcd_dvd_right ..
  have h₉ := Nat.dvd_sub (dvd_mul_of_dvd_right h₇ 3) (dvd_mul_of_dvd_right h₈ 4)
  rw [show 3*a (4*m)-4*a (4*(m-1))=18 by omega] at h₉
  have h₁₀ : g∣6 := by
    have h₁₁ := Nat.le_of_dvd (by decide : 0<18) h₉
    have h₁₂ : ¬9∣g := fun h => (show ¬9∣a (4*m) by omega) (h.trans h₇)
    interval_cases g <;> first | decide | contradiction
  exact h₁₀

theorem cofactor_gcd {m N p q : ℕ} (hm : 13≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3)
    (hv : mult 2 (2*m)=2) (hn : 4*m-2<N) (he : ¬Earlier N)
    (h₁ : p∣m) (h₂ : q∣m-1) :
    Nat.gcd (a (4*p)) (a (4*q))=6 := by
  have h₃ := (prime_gcd hm hp ha hw hv hn he).2
  have h₄ := term_dvd (Nat.mul_dvd_mul_left 4 h₁)
  have h₅ := term_dvd (Nat.mul_dvd_mul_left 4 h₂)
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd
    ((show 6∣a 4 by decide).trans (term_dvd (dvd_mul_right ..)))
    ((show 6∣a 4 by decide).trans (term_dvd (dvd_mul_right ..))))
  rw [←h₃]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans h₄) ((Nat.gcd_dvd_right ..).trans h₅)

#print axioms cofactor_gcd
end A211384Edge
