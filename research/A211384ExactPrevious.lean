import A211384ExactFall

/-!
# The consecutive indices q(p−2) and (q−1)p

In the first OrderPair case suppose a((q−1)p)=a(q−1)a(p).
Write E=a(q) prime, F=E−1, X=a(p)=E²+E−1, Z=a(p−2). If E does
not divide Z, the earlier term at q(p−2) is a multiple of EZ, forcing
EZ<FX. If E divides Z, the extremal value E² is excluded by the
square-offset parity test. Hence Z < E² in both cases.
-/

namespace A211384ExactPrevious
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 2100000

theorem bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 5 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hplus : a (p+1)=(a q+2)*a q) (hpr : (a q).Prime)
    (hl : a (p-1)=(a q+2)*a (q-1))
    (hsmall : a (q*(p-1)) ≤ a ((q-1)*p)+a (q-1)*a p) :
    a (p-2)+2 ≤ (a q)^2 := by
  have hq' := OMA.A211384.prime_increment q (by omega) hq
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hE := hq₀.trans (increasing.id_le q)
  have hodd : ¬2 ∣ a q := fun hd => by
    rcases (Nat.dvd_prime hpr).mp hd with h|h <;> omega
  have hu := (A211384ExactQuarter.first hp hq (by omega) h he hplus hodd hl hsmall).1
  have hx : a p+1=(a q)^2+a q := by rw [hp',hl,hq'];ring
  have h₀ := increasing (show p-2 < p by omega)
  by_cases hdiv : a q ∣ a (p-2)
  · obtain ⟨m,hm⟩ := hdiv
    have h₁ : m < a q+1 := Nat.lt_of_mul_lt_mul_left
      (show a q*m < a q*(a q+1) by rw [← hm,mul_add,mul_one,← sq];omega)
    by_cases h₂ : m=a q
    · rw [h₂,← sq] at hm
      have ho : ¬ 2 ∣ a (p-2) := by
        rw [hm]
        exact fun h₃ => hodd (Nat.prime_two.dvd_of_dvd_pow h₃)
      have h₃ := A211384ExactParity.growth hp hq hq₀ h he ho
      have h₄ := Nat.pow_le_pow_left (show a p-a (p-2) ≤ a q by omega) 2
      omega
    have h₃ := Nat.mul_le_mul_left (a q) (show m+1 ≤ a q by omega)
    rw [mul_add,mul_one,← hm,← sq] at h₃
    omega
  have h₁ : q*(p-2) < (q-1)*p := by
    rw [Nat.mul_sub,Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left p hq.pos
    rw [mul_comm q 2]
    have h₂ := Nat.mul_le_mul_left q (show 2 ≤ p by omega)
    omega
  have h₂ := increasing h₁
  rw [hu] at h₂
  have h₃ := Nat.le_of_dvd (positive _ (Nat.mul_pos hq.pos (show 0 < p-2 by omega)))
    ((hpr.coprime_iff_not_dvd.mpr hdiv).mul_dvd_of_dvd_of_dvd
      (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  by_contra! hn
  have h₄ := Nat.mul_le_mul_left (a q) (show (a q)^2 ≤ a (p-2)+1 by omega)
  have h₅ : a q*(a q)^2 + 1 = a (q-1)*a p + 2*a q := by rw [hp',hl,hq']; ring
  rw [mul_add,mul_one] at h₄
  omega

end A211384ExactPrevious
