import A211384OrderPair
import A211384TwoCrossings

/-!
# A second prime gap forced by the exceptional upper-half equality

Suppose p+1=2q for primes p and q with a(p)+1 = 2a(q) and
a(p²) = a(p)². Then a doubles exactly from q(p−1) to p²−1.
This doubling propagates to every index j from (q−1)p to q(p−1).
In particular all q terms in the interval are divisible by three,
and the interval is prime-free.
-/

namespace A211384HalfGap
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem interval {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q)
    (h : p+1=2*q) (he : a (p^2) = (a p)^2) (hs : a p+1=2*a q) :
    ∀ i, (q-1)*p ≤ i → i ≤ q*(p-1) →
      a (2*i) = 2*a i ∧ 3 ∣ a i ∧ ¬ i.Prime := by
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hq' := OMA.A211384.prime_increment q hq3 hq
  have hcop : (a (q-1)).Coprime (a p) := by
    have hh : (a (p-1)).Coprime (a p) := by
      rw [hp',Nat.coprime_self_add_right]; exact Nat.coprime_one_right _
    exact hh.coprime_dvd_left (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))
  have hprev := Nat.le_of_dvd
    (positive _ (Nat.mul_pos (show 0 < q-1 by omega) hp.pos))
    (hcop.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  have ht : q*(p-1) = (q-1)*p+(p-q) := by
    rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]
    have := Nat.le_mul_of_pos_left p hq.pos
    omega
  have heq : 2*(q*(p-1))=p^2-1 := by
    rw [← mul_assoc,← h]
    simpa using (Nat.pow_two_sub_pow_two p 1).symm
  have h₂ : a (2*(q*(p-1))) = (2*a q)*a (p-1) := by
    rw [heq,(A211384SquareInterval.equality hp (by omega)
      (A211384GapDescent.equality hp (by omega) he) he).2.1,hs,mul_comm]
  obtain ⟨s,hs'⟩ := term_dvd (dvd_mul_left (p-1) q)
  have h₃ := increasing (show (q-1)*p < q*(p-1) by omega)
  have h₄ := increasing (show q*(p-1) < 2*(q*(p-1)) by omega)
  obtain ⟨j,hj⟩ := term_dvd (dvd_mul_left (q*(p-1)) 2)
  have hj' : 2 ≤ j := Nat.lt_of_mul_lt_mul_left
    (show a (q*(p-1))*1 < a (q*(p-1))*j by omega)
  have h₅ := Nat.mul_le_mul_left (a (q*(p-1))) hj'
  rw [← hj,h₂,hs',mul_comm (a (p-1)) s,mul_right_comm,mul_comm 2 (a q)] at h₅
  have hpu := positive _ (by omega : 0 < p-1)
  have hsu : s ≤ a q := Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right h₅ hpu) (by decide : 0 < (2:ℕ))
  have hsl : a (q-1) < s := Nat.lt_of_mul_lt_mul_right (show
      a (q-1)*a (p-1) < s*a (p-1) by
    rw [mul_comm s,← hs']
    exact (Nat.mul_le_mul_left _ (by omega : a (p-1) ≤ a p)).trans_lt
      (hprev.trans_lt h₃))
  rw [show s=a q by omega,mul_comm (a (p-1)) (a q)] at hs'
  have hd : a (2*(q*(p-1))) = 2*a (q*(p-1)) := by rw [h₂,hs',mul_assoc]
  intro i hi hi'
  have hlow : 3 ≤ i := by nlinarith [Nat.sub_add_cancel (show 1 ≤ q by omega)]
  have hflat : a (2*i) = 2*a i ∧ 3 ∣ a i := by
    rcases eq_or_lt_of_le hi' with hi'|hi'
    · subst i
      exact ⟨hd,(show 3 ∣ a 2 by decide).trans (term_dvd
        (show 2 ∣ q*(p-1) from dvd_mul_of_dvd_right (by omega) _))⟩
    apply A211384Jump.flat hd (by omega) hi'
    have h₆ := hprev.trans (increasing.monotone hi)
    have h₇ : q-1 ≤ a (q-1) := increasing.id_le _
    rw [hs',hq',add_mul,one_mul]
    have h₈ := Nat.mul_le_mul_left (a (q-1)) (show a (p-1) ≤ a p by omega)
    have h₉ := Nat.mul_le_mul_right (a (p-1)) (show 2 ≤ a (q-1) by omega)
    omega
  refine ⟨hflat.1,hflat.2,?_⟩
  intro hiP
  have ho : 2 ∣ i-1 := by obtain ⟨j,hj⟩ := hiP.odd_of_ne_two (by omega); omega
  have hpv := (show 3 ∣ a 2 by decide).trans (term_dvd ho)
  have hiA := OMA.A211384.prime_increment i hlow hiP
  omega

end A211384HalfGap
