import A211384Reflect19Residue

/-!
# Composite fourfold quotients and a stronger modulus

Every fourfold quotient is a product of two doubling quotients, so any
one exceeding 28 is at least 30. For a prime t congruent to 43 modulo
64, the divisibility by a(64) gives an obstruction up through 40.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge18
set_option maxRecDepth 48000
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

variable {t : ℕ}

theorem composite_four (hm : 0 < m) (hh : 28*a m < a (4*m)) : 30*a m ≤ a (4*m) := by
  have h₀ := mult_lower hm 2
  have h₁ := mult_lower (show 0<2*m by omega) 2
  rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),mult_eq 2 m,←mul_assoc] at hh ⊢
  have hv := Nat.lt_of_mul_lt_mul_right hh
  apply Nat.mul_le_mul_right
  by_contra! hx
  have h₂ : (mult 2 (2*m)*mult 2 m).Prime := by
    rw [show mult 2 (2*m)*mult 2 m=29 by omega]
    decide
  have h₃ : mult 2 (2*m) < mult 2 (2*m)*mult 2 m := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < mult 2 m by omega)
      (show 0 < mult 2 (2*m) by omega)
  exact Nat.not_prime_of_dvd_of_ne (dvd_mul_right (mult 2 (2*m)) (mult 2 m))
    (by omega) h₃.ne h₂

theorem residue64 (hp : t.Prime) (ht : t%64=43) (hv : mult 3 t<44) :
    mult 3 (t-1) ≠ mult 3 t := by
  intro hs
  have h₀ := scale_constant_dvd (by omega) hp hs
  rw [show a 3=4 by decide] at h₀
  have h₁ := (by decide +kernel : 5040∣a 64).trans (term_dvd (show 64∣3*t-1 by omega))
  have h₂ := (by decide : 3∣a 2).trans (term_dvd (show 2∣t-1 by omega))
  have h₃ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₄ := increasing (show 3*t-1<3*t by omega)
  have h₅ : a (3*t) = a (3*(t-1)) + mult 3 t := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one]
  have h₆ := mult_eq 3 (t-1)
  rw [hs] at h₆
  have hl : 28 ≤ mult 3 t := le_of_not_gt fun hh => residue32 hp (by omega) hh hs
  rcases (show mult 3 t=28 ∨ mult 3 t=32 ∨ mult 3 t=36 ∨ mult 3 t=40 by omega)
    with he|he|he|he <;> rw [he] at h₆ <;> omega

theorem fourth64 (hm : 2^128 ≤ m)
    (hs : ∃ f : Fin 100001 ↪o ℕ, ∀ i, (f i).Prime ∧ m < f i ∧ 3*f i < 4*m ∧ f i%64=43) :
    44*a m < a (4*m) := by
  by_contra! hb
  obtain ⟨f,hf⟩ := hs
  have hc (i : Fin 100001) : a (3*(f i-1))+a m ≤ a (3*f i) := by
    obtain ⟨hp,hl,hu,ht⟩ := hf i
    have h₀ := increasing hl
    have h₁ := increasing hu
    have h₂ := Nat.lt_of_mul_lt_mul_right
      (show mult 3 (f i)*a (f i)<44*a (f i) by rw [←mult_eq];omega)
    by_contra! hh
    exact residue64 hp ht h₂
      (bounded_steady (by decide) hm hp hl hu hb (by decide : 1≤3) le_rfl hh)
  have h₀ (i : Fin 100001) : (i.val+1)*a m ≤ a (3*f i) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      simp only [zero_add,one_mul]
      exact (Nat.le_add_left ..).trans (hc ⟨0,hi⟩)
    | succ i ih =>
      have hi' : i < 100001 := by omega
      have h₁ := f.strictMono (show (⟨i,hi'⟩ : Fin 100001) < ⟨i+1,hi⟩ by simp)
      have h₂ := (ih hi').trans (increasing.monotone
        (show 3*f ⟨i,hi'⟩ ≤ 3*(f ⟨i+1,hi⟩-1) by omega))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₂ _).trans (hc ⟨i+1,hi⟩)
  have h₁ := h₀ 43
  change 44*a m ≤ a (3*f 43) at h₁
  have h₂ := increasing (hf 43).2.2.1
  omega

end A211384Reflect19
#print axioms A211384Reflect19.composite_four
#print axioms A211384Reflect19.residue64
#print axioms A211384Reflect19.fourth64
