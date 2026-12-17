import A211384Dual18High

/-!
# Excluding eighty-one times a prime at the first quotient of two below four
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem first_exact (hl : FirstLow d) (hv : mult 2 d=2) : a d=M d := by
  have hd := hl.large
  have h₁ := Nat.mul_le_mul_right (a (d-1)) hl.prev
  rw [←mult_eq] at h₁
  have h₂ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 d,hv] at h₂
  have hg := greedy d (by omega)
  rcases (drop_two (by omega) hv (by have := hl.prev;omega)).2.1 with h|h
  · exact h
  omega

theorem first81 (hl : FirstLow (81*q)) (hq : q.Prime) (hv : mult 2 (81*q)=2) :
    False := by
  have hd := hl.large
  have ha := first_exact hl hv
  have hc : Cut 3 2 (3^3*q) 1 2 37 := by
    apply Cut.at_power (t:=1) Nat.prime_three hq
    decide +kernel
  have h₀ := hc.dvd Nat.prime_three (by omega) (by omega) (by decide) (by decide)
    (by rw [one_mul,show 3*(3^3*q)=81*q by omega];exact ha)
    (by rwa [show 3*(3^3*q)=81*q by omega])
  rw [show 3^3*q=27*q by omega,one_mul] at h₀
  have hy := mult_lower (by omega : 0<27*q) 3
  have hz : mult 3 (27*q)=37 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 37)).mp h₀ with h|h <;> omega
  have h₁ := mult_eq 2 (81*q)
  rw [hv,show 81*q=3*(27*q) by omega,mult_eq 3 (27*q),hz] at h₁
  rw [show 2*(3*(27*q))=162*q by omega] at h₁
  have h₂ := term_dvd (show 2*(27*q)∣162*q from ⟨3,by omega⟩)
  rw [mult_eq 2 (27*q),h₁,←mul_assoc 2] at h₂
  have h₃ := Nat.dvd_of_mul_dvd_mul_right (pos _ (show 0<27*q by omega)) h₂
  have h₄ := before_low hl (n:=27*q) (by omega) (by omega)
  have h₅ := short_six (m:=2*(27*q)) (n:=162*q) hl (by omega) (by omega) (by omega)
  rw [mult_eq 2 (27*q),h₁,←mul_assoc,←mul_assoc] at h₅
  have hh := Nat.le_of_mul_le_mul_right h₅ (pos _ (by omega))
  have h₆ : mult 2 (27*q)≤12 := by omega
  interval_cases mult 2 (27*q) <;> omega

end A211384Dual18
#print axioms A211384Dual18.first81
