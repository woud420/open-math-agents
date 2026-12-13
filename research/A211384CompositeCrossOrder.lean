import A211384CompositeCross

/-!
# Strict ordering of the crossing coefficients

When a(p) and a(q−1) are coprime, and conversely, define integers c,d
by a(p(q−1))=c a(p) a(q−1) and a((p−1)q)=d a(p−1) a(q).
For p<q odd primes and q at least 3p/2, if c is bounded and the
height at pq is at most a(q)², then d<c. The strict inequality uses
the polynomial window theorem between these two crossings.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2000

variable {p q c d : ℕ}

private theorem distance (hp : 3≤p) (hq : 3*p≤2*q) :
    p*(q-1)-(q-p)=(p-1)*q ∧ p*(q-1)<q^2 := by
  rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul,sq]
  have h₀ := Nat.le_mul_of_pos_left q (by omega : 0 < p)
  have := Nat.mul_lt_mul_of_pos_right (show p < q by omega) (by omega : 0<q)
  omega

theorem strict_crossing :
    ∀ᶠ q : ℕ in atTop, ∀ Q p c d : ℕ, 0<Q → Q^1601 ≤ q →
      p.Prime → 3≤p → 3*p≤2*q → q.Prime → q≤Q*p →
      a (p*q) ≤ (q*a q)^2 → c≤q →
      a (p*(q-1))=a p*a (q-1)*c → a ((p-1)*q)=a (p-1)*a q*d → d<c := by
  filter_upwards [A211384Shift.polynomial_interval 1] with q hw Q p c d
    hQ hQ' hp hp₃ hq₃ hq hqp hA hc h₁ h₂
  obtain ⟨he,he'⟩ := distance hp₃ hq₃
  have hpq : p<q := by omega
  have hQ₂ : 2≤Q := by
    by_contra! h
    have := Nat.mul_le_mul_right p (show Q≤1 by omega)
    omega
  have h₃ : q^2≤Q*(p*(q-1)+1) := by
    have hn : q≠Q*p := by
      intro h
      rcases (Nat.dvd_prime hq).mp (show p∣q by rw [h]; exact dvd_mul_left ..)
        with h|h <;> omega
    have h₈ := Nat.mul_le_mul_right (q-1) (show q+1≤Q*p by omega)
    rw [mul_add,mul_one,←mul_assoc]
    rw [Nat.mul_sub,mul_one] at h₈
    rw [add_mul q,one_mul,←sq q] at h₈
    omega
  have hw' := hw Q (p*(q-1)) (q-p) hQ hQ' h₃ he' (by
    have := Nat.mul_le_mul_right (q-p) hQ₂
    rw [mul_assoc 2]
    omega)
  rw [he,pow_one] at hw'
  have h₄ := increasing.monotone (Nat.mul_le_mul_left p (Nat.sub_le q 1))
  have h₅ := hw'.resolve_left (not_lt.mpr (h₄.trans hA))
  rw [h₁,h₂] at h₅
  have hx := OMA.A211384.prime_increment p hp₃ hp
  have hz := OMA.A211384.prime_increment q (by omega) hq
  by_contra! h
  have h₆ := Nat.mul_le_mul_left (a (p-1)*a q) h
  have h₇ := Nat.mul_le_mul_right (a q) hc
  have h₈ := Nat.mul_le_mul_right c
    (show a p*a (q-1) ≤ a (p-1)*a q + a q by rw [hx,hz];nlinarith)
  rw [add_mul,mul_comm (a q) c] at h₈
  omega

end A211384Composite

#print axioms A211384Composite.strict_crossing
