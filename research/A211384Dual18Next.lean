import A211384Dual18Joint

/-!
# The next odd square also cannot give the first loss at two

Removing the initial factor of three leaves a prime row 1283.
The recovered quotient would be its product with two, with
two proper factors both larger than two.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem first121 (hl : FirstLow (121*q)) (hq : q.Prime) (hv : mult 2 (121*q)=2) :
    False := by
  have hd := hl.large
  have ha := first_exact hl hv
  have hc : Cut 11 2 (11^1*q) 1 2 1283 := by
    apply Cut.at_power (t:=1) (by decide) hq
    unfold missing mult
    rw [←table_eq (11*(11^1)) (by decide) (by decide),←table_eq (11^1) (by decide) (by decide),
      ←table_eq (2*(11*(11^1))) (by decide) (by decide)]
    decide +kernel
  have h₀ := hc.dvd (by decide) (by omega) (by omega) (by decide) (by decide)
    (by rw [one_mul,show 11*(11^1*q)=121*q by omega];exact ha)
    (by rwa [show 11*(11^1*q)=121*q by omega])
  rw [pow_one,one_mul] at h₀
  have hy := mult_lower (by omega : 0<11*q) 11
  have hz : mult 11 (11*q)=1283 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 1283)).mp h₀ with h|h <;> omega
  have h₁ := mult_eq 2 (121*q)
  rw [hv,show 121*q=11*(11*q) by omega,mult_eq 11 (11*q),hz] at h₁
  have h₂ := term_dvd (Nat.mul_dvd_mul_left 2 (dvd_mul_left (11*q) 11))
  rw [mult_eq 2 (11*q),h₁,←mul_assoc 2] at h₂
  have h₃ := Nat.dvd_of_mul_dvd_mul_right (pos _ (show 0<11*q by omega)) h₂
  have h₄ := before_low hl (n:=11*q) (by omega) (by omega)
  have h₅ := short_six (m:=2*(11*q)) (n:=2*(11*(11*q))) hl (by omega) (by omega) (by omega)
  rw [mult_eq 2 (11*q),h₁,←mul_assoc,←mul_assoc] at h₅
  have hh := Nat.le_of_mul_le_mul_right h₅ (pos _ (by omega))
  exact (by decide +kernel : ∀ i : Fin 428, 4≤ i.val → i.val ∣ 2*1283 → False)
    ⟨mult 2 (11*q),by omega⟩ h₄ h₃

end A211384Dual18
#print axioms A211384Dual18.first121
