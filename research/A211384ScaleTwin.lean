import A211384ScalePacking

/-!
# A descent criterion between any two indices of doubling quotient two

Suppose x<y≤2x and a(2x)=2a(x), a(2y)=2a(y). The interval (x,y)
can contain any prime t after the first one only if the increments
from 2t−2 to 2t sum to three. If 2t−1 is composite and t≥14, one
of 2t−1 and 2t is a bad index strictly below 2y. Without minimality
the primes 17 mod 48 cannot occur after the first prime.
-/

namespace A211384Scale
open Filter Finset OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1500000

variable {x y s t : ℕ}

theorem between_prime (hx : a (2*x)=2*a x) (hy : a (2*y)=2*a y) (hyx : y≤2*x)
    (hs : s.Prime) (ht : t.Prime) (h₀ : 3≤s)
    (h₁ : x<s) (h₂ : s<t) (h₃ : t<y) :
    mult 2 (t-1)=3 ∧ mult 2 t=3 ∧
      (a (2*t-1)=3*a (t-1)+1 ∨ a (2*t-1)=3*a (t-1)+2) := by
  have ha := (increasing.monotone hyx).trans hx.le
  have hb := increasing h₁
  have hc := increasing h₂
  have hd := (increasing (show 2*t<2*y by omega)).trans_eq hy
  have he := OMA.A211384.prime_increment t (by omega) ht
  have lower (r : ℕ) (hr : r.Prime) (hr₀ : 3≤r) : 3≤mult 2 r := by
    have := prime_multiple hr hr₀
    have := mult_lower hr.pos 2
    omega
  have hf := Nat.mul_le_mul_right (a s) (lower s hs h₀)
  rw [←mult_eq] at hf
  have hg := increasing.monotone (show 2*s≤2*(t-1) by omega)
  have hh := increasing (show 2*(t-1)<2*t-1 by omega)
  have hi := increasing (show 2*t-1<2*t by omega)
  have hj : mult 2 t=3 := by
    have := lower t ht (by omega)
    by_contra! h
    have hu := Nat.mul_le_mul_right (a t) (show 4≤mult 2 t by omega)
    rw [←mult_eq] at hu
    omega
  have hk : mult 2 (t-1)=3 := by
    have hb' := increasing.monotone (show s≤t-1 by omega)
    rcases lt_trichotomy (mult 2 (t-1)) 3 with h|h|h
    · have hu := Nat.mul_le_mul_right (a (t-1)) (show mult 2 (t-1)≤2 by omega)
      have hu' := Nat.mul_le_mul_right (a t) (show 3≤mult 2 t by omega)
      rw [←mult_eq] at hu hu'
      omega
    · exact h
    have hu := Nat.mul_le_mul_right (a (t-1)) (show 4≤mult 2 (t-1) by omega)
    rw [←mult_eq] at hu
    omega
  rw [mult_eq 2 (t-1),hk] at hh
  rw [mult_eq 2 t,hj] at hi
  exact ⟨hk,hj,by omega⟩

theorem between_descent (hx : a (2*x)=2*a x) (hy : a (2*y)=2*a y) (hyx : y≤2*x)
    (hs : s.Prime) (ht : t.Prime) (h₀ : 3≤s)
    (h₁ : x<s) (h₂ : s<t) (h₃ : t<y)
    (hl : 14≤t) (hn : ¬(2*t-1).Prime) :
    Bad (2*t-1) ∨ Bad (2*t) := by
  obtain ⟨h₄,h₅,h₆⟩ := between_prime hx hy hyx hs ht h₀ h₁ h₂ h₃
  rcases h₆ with h|h
  · left
    refine ⟨by omega,hn,by omega,by omega,?_⟩
    rw [show 2*t-1-1=2*(t-1) by omega,mult_eq 2 (t-1),h₄,h]
  right
  refine ⟨by omega,?_,by omega,by omega,?_⟩
  · intro hp
    exact ((Nat.dvd_prime hp).mp (dvd_mul_right 2 t)).elim (by omega) (by omega)
  rw [mult_eq 2 t,h₅,OMA.A211384.prime_increment t (by omega) ht,h]
  omega

theorem between_gcd (hx : a (2*x)=2*a x) (hy : a (2*y)=2*a y) (hyx : y≤2*x)
    (hs : s.Prime) (ht : t.Prime) (h₀ : 3≤s)
    (h₁ : x<s) (h₂ : s<t) (h₃ : t<y) {d e : ℕ}
    (hd : d∣t-1) (he : e∣2*t-1) :
    Nat.gcd (a d) (a e) ≤ 2 := by
  have h₄ := (Nat.gcd_dvd_left (a d) (a e)).trans (term_dvd hd)
  have h₅ := (Nat.gcd_dvd_right (a d) (a e)).trans (term_dvd he)
  have h₆ := Nat.dvd_sub h₅ (dvd_mul_of_dvd_right h₄ 3)
  have h₇ := (between_prime hx hy hyx hs ht h₀ h₁ h₂ h₃).2.2
  exact (Nat.le_of_dvd (by omega : 0 < a (2*t-1)-3*a (t-1)) h₆).trans (by omega)

theorem between_residue (hx : a (2*x)=2*a x) (hy : a (2*y)=2*a y) (hyx : y≤2*x)
    (hs : s.Prime) (ht : t.Prime) (h₀ : 3≤s)
    (h₁ : x<s) (h₂ : s<t) (h₃ : t<y) :
    t%48 ≠ 17 := by
  intro h
  have hu := between_gcd hx hy hyx hs ht h₀ h₁ h₂ h₃
    (show 16∣t-1 by omega) (show 3∣2*t-1 by omega)
  exact (by decide +kernel : ¬Nat.gcd (a 16) (a 3)≤2) hu

end A211384Scale
#print axioms A211384Scale.between_descent
#print axioms A211384Scale.between_gcd
#print axioms A211384Scale.between_residue
