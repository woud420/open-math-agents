import A211384EdgeSeven

/-!
# A forced increase at primes congruent to 11 modulo 16

Where both tripling quotients are below 13, equality is impossible.
Indeed 4 divides the common quotient and 12 divides the difference
a(3t−1)−a(3t−3), which must be smaller than the quotient.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2200000

variable {m r s t N : ℕ}

theorem nine_jump (hp : t.Prime) (hl : 15≤t) (hr : t%16=11)
    (hu : mult 3 t≤13) : 12*a (3*t)>13*a (3*(t-1)) := by
  have h₀ := OMA.A211384.prime_increment t (by omega) hp
  have h₁ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₂ := increasing (show 3*t-1<3*t by omega)
  have h₃ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 (t-1)))
  have h₄ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 t))
  have h₅ := (show 12∣a 16 by decide +kernel).trans (term_dvd (show 16∣3*t-1 by omega))
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣t-1 by omega))
  have h₇ : t-1≤a (t-1) := increasing.id_le _
  have h₈ : mult 3 (t-1)< mult 3 t := by
    by_contra! h
    rcases lt_or_eq_of_le h with h|h
    · have hh := Nat.mul_le_mul_right (a (t-1)) (show mult 3 t+1≤ mult 3 (t-1) by omega)
      rw [add_mul,one_mul,←mult_eq] at hh
      rw [mult_eq 3 t,h₀,mul_add,mul_one] at h₂
      omega
    rw [mult_eq 3 t,h] at h₄
    rw [mult_eq 3 t,h] at h₂
    rw [mult_eq 3 (t-1)] at h₁ h₃
    rw [h₀,mul_add,mul_one] at h₂ h₄
    have hh : 4∣mult 3 (t-1) := by omega
    have hi := Nat.mul_dvd_mul hh h₆
    omega
  have h₉ : 13*mult 3 (t-1)≤12*mult 3 t := by omega
  have h₁₀ := Nat.mul_le_mul_right (a (t-1)) h₉
  rw [mul_assoc,mul_assoc,←mult_eq] at h₁₀
  rw [mult_eq 3 t,h₀,mul_add,mul_one]
  omega

theorem no_nine_pair (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=9)
    (hr : r.Prime) (hs : s.Prime) (hl : m<r) (hj : r<s) (hb : 3*s≤4*m-2)
    (h₁ : r%16=11) (h₂ : s%16=11) : False := by
  obtain ⟨h₃,h₄,h₅⟩ := triple_between hm ha hw
  have h₆ : mult 3 m=12 := by omega
  have h₇ := increasing.monotone (show 3*m≤3*(r-1) by omega)
  have h₈ := increasing.monotone (show 3*r≤3*(s-1) by omega)
  have h₉ := increasing.monotone hb
  rw [mult_eq 3 m,h₆] at h₇
  rw [show 4*m-2=2*(2*m-1) by omega,mult_eq 2 (2*m-1),hw] at h₉
  rw [mult_eq 2 m,ht] at ha
  have high (t : ℕ) (hl : m<t) (hh : t≤ s) : mult 3 t≤13 := by
    by_contra! h
    have h₁₀ := increasing hl
    have h₁₁ := increasing.monotone (Nat.mul_le_mul_left 3 hh)
    have h₁₂ := Nat.mul_le_mul_right (a t) (show 14 ≤ mult 3 t by omega)
    rw [←mult_eq] at h₁₂
    omega
  have h₁₀ := nine_jump hr (by omega) h₁ (high r hl hj.le)
  have h₁₁ := nine_jump hs (by omega) h₂ (high s (by omega) le_rfl)
  omega

#print axioms nine_jump
#print axioms no_nine_pair
end A211384Edge
