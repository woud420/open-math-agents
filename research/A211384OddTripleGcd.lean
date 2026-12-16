import A211384OddTripleQuantitative

/-!
# Equivalent conditions on the common quotient and greedy multiplier
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

def extra (s t z : ℕ) := a (s*(t*z)) / (a (s*z)).lcm (a (t*z))

theorem extra_eq (s t z : ℕ) :
    extra s t z * (a (s*z)).lcm (a (t*z)) = a (s*(t*z)) := by
  apply Nat.div_mul_cancel
  apply Nat.lcm_dvd
  · apply term_dvd
    rw [mul_left_comm]
    exact dvd_mul_left ..
  exact term_dvd (dvd_mul_left ..)

theorem extra_reduction (hs : 0< s) (ht : 0<t) (hz : 0<z) :
    B*mult s (t*z)< mult s z ↔ B*extra s t z< shared s t z := by
  let P := (a (s*z)).lcm (a (t*z))
  have hp : 0<P := Nat.lcm_pos (pos _ (Nat.mul_pos hs hz)) (pos _ (Nat.mul_pos ht hz))
  have h₁ : mult s z*a (t*z)=shared s t z * P := by
    unfold P shared
    rw [mult_eq s z,mult_eq t z,Nat.lcm_mul_right,←mul_assoc,←mul_assoc,Nat.gcd_mul_lcm]
  have h₂ : B*mult s (t*z)*a (t*z) = B*extra s t z*P := by
    unfold P
    rw [mul_assoc,←mult_eq,mul_assoc,extra_eq]
  exact (Nat.mul_lt_mul_right (pos _ (Nat.mul_pos ht hz))).symm.trans
    (by rw [h₂,h₁];exact Nat.mul_lt_mul_right hp)

theorem greedy_dvd_extra (hs : s.Prime) (ht : t.Prime) (hz : 0<z) :
    a (s*(t*z)) / M (s*(t*z)) ∣ extra s t z := by
  have hn := Nat.mul_le_mul hs.two_le (Nat.mul_le_mul ht.two_le hz)
  have hs' : a (s*z) ∣ M (s*(t*z)) := by
    rw [mul_left_comm s t]
    apply Finset.dvd_lcm (f:=a)
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by
      simpa using Nat.mul_lt_mul_of_pos_right ht.one_lt (Nat.mul_pos hs.pos hz)⟩
  have ht' : a (t*z) ∣ M (s*(t*z)) := by
    apply Finset.dvd_lcm (f:=a)
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by
      simpa using Nat.mul_lt_mul_of_pos_right hs.one_lt (Nat.mul_pos ht.pos hz)⟩
  apply Nat.dvd_of_mul_dvd_mul_right
    (Nat.lcm_pos (pos _ (Nat.mul_pos hs.pos hz)) (pos _ (Nat.mul_pos ht.pos hz)))
  rw [extra_eq]
  exact (Nat.mul_dvd_mul_left _ (Nat.lcm_dvd hs' ht')).trans (dvd_of_eq
    (Nat.div_mul_cancel (modulus_dvd (by omega))))

theorem big_common (hs : s.Prime) (ht : t.Prime) (hz : 0<z)
    (hh : B*mult s (t*z)< mult s z) :
    B*(a (s*(t*z))/M (s*(t*z))) < shared s t z ∧
    B*extra s t z < shared s t z ∧ B*mult t (s*z)< mult t z := by
  have h₁ := (extra_reduction hs.pos ht.pos hz).mp hh
  have h₂ : 0<extra s t z := Nat.pos_of_mul_pos_right (by
    rw [extra_eq]
    exact pos _ (Nat.mul_pos hs.pos (Nat.mul_pos ht.pos hz)) :
      0<extra s t z * (a (s*z)).lcm (a (t*z)))
  have h₃ := Nat.mul_le_mul_left B (Nat.le_of_dvd h₂ (greedy_dvd_extra hs ht hz))
  refine ⟨h₃.trans_lt h₁,h₁,(extra_reduction ht.pos hs.pos hz).mpr ?_⟩
  unfold extra shared
  rw [mul_left_comm t s,Nat.lcm_comm,Nat.gcd_comm]
  exact h₁

theorem Below.common (h : Below N r B) :
    ∃ s t z, s.Prime ∧ t.Prime ∧ ¬2∣s ∧ ¬2∣t ∧ t≠s ∧ r∣z ∧ ¬2∣z ∧
      1<z ∧ s*(t*z)<N ∧ B*(a (s*(t*z))/M (s*(t*z))) < shared s t z ∧
      B*extra s t z < shared s t z ∧
      B*mult s (t*z)< mult s z ∧ B*mult t (s*z)< mult t z := by
  obtain ⟨s,t,z,hs,ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hh⟩ := h
  obtain ⟨hu,hv,hw⟩ := big_common hs ht (by omega : 0<z) hh
  exact ⟨s,t,z,hs,ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hu,hv,hh,hw⟩

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Below.common
#print axioms A211384OddTriple.Weighted.extra_reduction
#print axioms A211384OddTriple.Weighted.big_common
