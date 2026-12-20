import A211384Track22FiniteTieMassBits

/-!
# The sequence has at most n times the square root of n binary digits
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_mass_prime_sum (x : Nat)
    (hi : ∀ i, i<x → 0< i → (tieBits i)^2≤ i^3) :
    (10000*tieSum x)^2≤9800^2*x^3 := by
  apply tie_mass_contraction (fun _ hr=>(Nat.mem_primeFactors.mp hr).1)
  intro r hr
  have hh := tie_mass_div hr
  apply Nat.le_trans (Nat.mul_le_mul_right _ (hi _ hh.2 hh.1))
  rw [←Nat.mul_pow,Nat.div_mul_cancel (Nat.mem_primeFactors.mp hr).2.1]

theorem tie_mass_increase (hy : y^2≤x^3) : (y+1)^2≤(x+1)^3 := by
  have h₁ : y≤x^2 := by
    by_cases ht : x=0
    · simp [ht] at *
      omega
    have hl := Nat.pow_le_pow_right (Nat.pos_of_ne_zero ht) (by decide : 3≤2*2)
    rw [Nat.pow_mul] at hl
    exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge (Nat.le_trans hy hl)
      (Nat.pow_lt_pow_left hg (by decide)))
  nlinarith

theorem tie_mass_increment (hy : (10000*y)^2≤9800^2*x^3) (hx : 14≤x) :
    (y+1)^2≤x^3 := by
  have hh := Nat.mul_le_mul_left (200^2) (Nat.pow_le_pow_left hx 3)
  have ht := tie_mass_add hy (Nat.le_trans (by decide : 10000^2≤200^2*14^3) hh)
  rw [show 10000*y+10000=10000*(y+1) by ring,Nat.mul_pow] at ht
  exact Nat.le_of_mul_le_mul_left ht (by decide)

theorem tie_mass_universal (hx : 0<x) : (tieBits x)^2≤x^3 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : 14≤x
    · apply Nat.le_trans (Nat.pow_le_pow_left (tie_mass_step (by omega)) _)
      rcases le_total (tieBits (x-1)) (tieSum x) with he|he
      · rw [max_eq_right he]
        exact tie_mass_increment (tie_mass_prime_sum x ih) hh
      rw [max_eq_left he]
      have ht := tie_mass_increase (ih (x-1) (by omega) (by omega))
      rwa [Nat.sub_add_cancel hx] at ht
    interval_cases x <;> decide +kernel

end A211384Rounding
#print axioms A211384Rounding.tie_mass_prime_sum
#print axioms A211384Rounding.tie_mass_increase
#print axioms A211384Rounding.tie_mass_increment
#print axioms A211384Rounding.tie_mass_universal
