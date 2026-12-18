import A211384Reflect19Residue

/-!
# Nonsteady tripling at primes congruent to 43 modulo 64

If Q₃(t) is steady, its value g is a multiple of four. The interval
with endpoints g a(t−1), g a(t) then has length g and its left endpoint
is divisible by 3g. For g below 44 the interval cannot contain a
multiple of 5040, the term required at index 3t−1.
-/

namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge18
set_option maxRecDepth 48000
set_option maxHeartbeats 3000000
variable {m t n : ℕ}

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
  have hl : 28 ≤ mult 3 t := le_of_not_gt fun hh =>
    A211384Reflect19.residue32 hp (by omega) hh hs
  rcases (show mult 3 t=28 ∨ mult 3 t=32 ∨ mult 3 t=36 ∨ mult 3 t=40 by omega)
    with he|he|he|he <;> rw [he] at h₆ <;> omega

theorem spread64 (hm : 2^128 ≤ m) (hb : a n≤44*a m)
    (f : Fin 100001 ↪o ℕ)
    (hf : ∀ i, (f i).Prime ∧ m<f i ∧ 3*f i<n ∧ f i%64=43) (i : Fin 100001) :
    a (3*m)+(i.val+1)*a m ≤ a (3*f i) := by
  have hc (i : Fin 100001) : a (3*(f i-1))+a m ≤ a (3*f i) := by
    obtain ⟨hp,hl,hu,ht⟩ := hf i
    have h₀ := increasing hl
    have h₁ := increasing hu
    have h₂ := Nat.lt_of_mul_lt_mul_right
      (show mult 3 (f i)*a (f i)<44*a (f i) by rw [←mult_eq];omega)
    by_contra! hh
    exact residue64 hp ht h₂
      (bounded_steady (by decide) hm hp hl hu hb (by decide : 1≤3) le_rfl hh)
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero =>
    simp only [zero_add,one_mul]
    have := (hf 0).2.1
    exact (Nat.add_le_add_right (increasing.monotone (show 3*m≤3*(f 0-1) by omega)) _).trans (hc 0)
  | succ i ih =>
    have hi' : i < 100001 := by omega
    have h₁ := f.strictMono (show (⟨i,hi'⟩ : Fin 100001) < ⟨i+1,hi⟩ by simp)
    have h₂ := (ih hi').trans (increasing.monotone
      (show 3*f ⟨i,hi'⟩ ≤ 3*(f ⟨i+1,hi⟩-1) by omega))
    rw [Nat.succ_mul _ (a m),←add_assoc]
    exact (Nat.add_le_add_right h₂ _).trans (hc ⟨i+1,hi⟩)

theorem fortyfour (hm : 2^128 ≤ m)
    (hs : ∃ f : Fin 100001 ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 3*f i<n ∧ f i%64=43) :
    44*a m < a n := by
  by_contra! hb
  obtain ⟨f,hf⟩ := hs
  have h := spread64 hm hb f hf 43
  change a (3*m)+44*a m ≤ a (3*f 43) at h
  have := increasing (hf 43).2.2.1
  omega

end A211384Dyn19
#print axioms A211384Dyn19.residue64
#print axioms A211384Dyn19.fortyfour
