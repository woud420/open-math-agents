import A211384SuperTripleOffsetFull

/-!
# Sequence growth beats the quotient decrease at variable prime spacing
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

theorem variable_ratio (hv : 0<v) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ p∈d.primeFactors, ∀ q∈d.primeFactors, p<q →
      ∀ t : ℕ, 2≤t → (v+1)*(p*t)≤v*q →
        t^k*a t*left d p q^2 < right d p q^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (full_product hv k)
  filter_upwards [eventually_ge_atTop (N^2)] with d hd p hp q hq ho t ht h
  obtain ⟨hy,hx,_,_,he⟩ := indices hp hq ho
  have h₃ := (Nat.prime_of_mem_primeFactors hp).pos
  have h₄ : 0<left d p q := by
    apply Nat.mul_pos
    · exact Nat.pos_of_mul_pos_right ((apos (Nat.mul_pos h₃ (hy.trans hx))).trans_eq
        (mul_Q _ _).symm)
    exact Nat.pos_of_mul_pos_right ((apos (by omega : 0<2*(d/q))).trans_eq (mul_Q _ _).symm)
  have hs := hN _ (threshold hp hq ho hd) (2*(d/q)) t (by omega) ht (by
    apply Nat.le_of_mul_le_mul_left _ h₃
    calc
      _ = (v+1)*(p*t)*(2*(d/q)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = _ := by rw [mul_assoc v,←he];ring)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (2*(d/q))^2)
  calc
    _ = left d p q^2 * (t^k * (a (2*(d/q))^2 * a t)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hs (pow_pos h₄ _)
    _ = _ := by rw [←mul_pow,balance hp hq,mul_pow]

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.variable_ratio
