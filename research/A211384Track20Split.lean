import A211384Track20Distinct
import A211384AP19Verified
import A211384Bit19After

/-!
# Removing the full factor of 24 before selecting two different primes
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
theorem split_twenty_four (hp : p.Prime) (hp₀ : 11≤p) :
    ∃ x y, 0<x ∧ 0<y ∧ x.Coprime y ∧ x*y*24=p^2-1 ∧ x∣p-1 ∧ y∣p+1 ∧
      ((x*24=4*(p-1) ∧ y*24=6*(p+1)) ∨ (x*24=6*(p-1) ∧ y*24=4*(p+1)) ∨
       (x*24=2*(p-1) ∧ y*24=12*(p+1)) ∨ (x*24=12*(p-1) ∧ y*24=2*(p+1))) := by
  obtain ⟨x,y,hx,hy,h,h₀,h₁,h₂,hw⟩ := eight_split hp hp₀
  have h₃ : ¬3∣p := fun he => ((Nat.dvd_prime hp).mp he).elim (by omega) (by omega)
  have h₄ : 3∣x ∨ 3∣y := by
    have h₅ : 3∣p-1 ∨ 3∣p+1 := by omega
    have h₆ : 3∣x*y*8 := by
      rw [h₀,show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact h₅.elim (fun hh => dvd_mul_of_dvd_right hh _) (fun hh => dvd_mul_of_dvd_left hh _)
    exact Nat.prime_three.dvd_mul.mp ((Nat.prime_three.dvd_mul.mp h₆).resolve_right (by decide))
  rcases h₄ with ⟨z,hz⟩|⟨z,hz⟩
  · have hd : z∣x := ⟨3,by rw [hz,mul_comm]⟩
    refine ⟨z,y,by omega,hy,h.of_dvd_left hd,?_,hd.trans h₁,h₂,?_⟩
    · rw [←h₀,hz];ring
    rcases hw with h|h <;> omega
  have hd : z∣y := ⟨3,by rw [hz,mul_comm]⟩
  refine ⟨x,z,hx,by omega,h.of_dvd_right hd,?_,h₁,hd.trans h₂,?_⟩
  · rw [←h₀,hz];ring
  rcases hw with h|h <;> omega

theorem twelve (hm : 600≤ m) : 210*a m≤a (12*m) := by
  have h₁ := A211384AP19.six (by omega : 155≤4*m) (by omega : 12*(4*m)≤5*(12*m))
  rw [show 12*m=3*(4*m) by omega,mult_eq 3] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_right h₁
  rw [show 12*m=3*(4*m) by omega,mult_eq 3,show 210*a m=7*(30*a m) by ring]
  exact Nat.mul_le_mul h₂ (thirty (by omega))

theorem two_twelve (hm : 600≤ m) (hn : 600≤n) (hl : m≤n+2) (hr : n≤ m+2) :
    1050*(a m*a n) ≤ a (2*m)*a (12*n) := by
  by_cases h : 5≤ mult 2 m
  · rw [mult_eq 2 m,show 1050*(a m*a n)=5*a m*(210*a n) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (twelve hn)
  have h₁ := after_low hm (by omega)
  have h₂ := A211384AP19.six (by omega : 155≤4*m-1) (by omega : 12*(4*m-1)≤5*(12*n))
  have h₃ := Nat.mul_le_mul_left 6 h₁.le
  have h₅ := increasing.monotone (show n≤2*m by omega)
  rw [show 1050*(a m*a n)=a n*(1050*a m) by ring]
  exact Nat.mul_le_mul h₅ (by omega)

end A211384Track20
#print axioms A211384Track20.split_twenty_four
#print axioms A211384Track20.twelve
#print axioms A211384Track20.two_twelve
