import A211384SuperTripleOffsetVariable

/-!
# Growth up to the exact spacing with an explicit doubling cost
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

theorem exact_multiple (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ p∈d.primeFactors, ∀ q∈d.primeFactors, p<q →
      ∀ t : ℕ, 2≤t → p*t≤q →
        t^k*a t*left d p q^2 < (Q 2 (d/q)*right d p q)^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (full_product (by decide : (0:ℕ)<1) k)
  filter_upwards [eventually_ge_atTop (N^2)] with d hd p hp q hq ho t ht h
  obtain ⟨hy,hx,_,_,he⟩ := indices hp hq ho
  have h₃ := (Nat.prime_of_mem_primeFactors hp).pos
  have h₄ : 0<left d p q := by
    apply Nat.mul_pos
    · exact Nat.pos_of_mul_pos_right ((apos (Nat.mul_pos h₃ (hy.trans hx))).trans_eq
        (mul_Q _ _).symm)
    exact Nat.pos_of_mul_pos_right ((apos (by omega : 0<2*(d/q))).trans_eq (mul_Q _ _).symm)
  have ht₂ : 2≤d/q := by
    have hw := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
    by_contra! h₂
    have hj : d=q := hw.symm.trans (by rw [show d/q=1 by omega, mul_one])
    rw [hj] at hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact ho.ne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mp hpd)
  have hs := hN _ (threshold hp hq ho hd) (d/q) t ht₂ ht (by
    apply Nat.le_of_mul_le_mul_left _ h₃
    calc
      _ = (p*t)*(2*(d/q)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = _ := by rw [←he,one_mul])
  apply Nat.lt_of_mul_lt_mul_right (a:=a (d/q)^2)
  calc
    _ = left d p q^2 * (t^k * (a (d/q)^2 * a t)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hs (pow_pos h₄ _)
    _ = _ := by rw [←mul_pow,balance hp hq,←mul_Q 2 (d/q),←mul_pow];ring

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.exact_multiple
