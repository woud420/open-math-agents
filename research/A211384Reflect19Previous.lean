import A211384EdgeSemiGcd

/-!
# An aligned predecessor of a unit step

Suppose n−1=pq, with p an odd prime. If a(p−1) is coprime to a(q),
then a(n−1) ≥ a(p)a(q). This applies in particular when p−1 divides n.
If q is also an odd prime and n is even, the multiplier of a(n−1)
over the lcm of a(p),a(q) is strictly larger than their gcd.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}

theorem previous_product (hp : p.Prime) (hp' : 3≤p) (hq : 0<q)
    (hc : (a (p-1)).Coprime (a q)) : a p*a q ≤ a (p*q) := by
  have h₀ := Nat.le_of_dvd (pos _ (Nat.mul_pos (show 0<p-1 by omega) hq))
    (hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right (p-1) q))
      (term_dvd (dvd_mul_left q (p-1))))
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_right (show p-1<p by omega) hq)
  rw [mult_eq p q] at h₁ ⊢
  exact Nat.mul_le_mul_right _ (by
    rw [OMA.A211384.prime_increment p hp' hp]
    exact Nat.lt_of_mul_lt_mul_right (h₀.trans_lt h₁))

theorem coprime_previous (hu : a n=a (n-1)+1) (hd : q∣n-1) (hp : p-1∣n) :
    (a (p-1)).Coprime (a q) := by
  have h₀ : (a n).Coprime (a (n-1)) := by rw [hu];simp
  exact (h₀.of_dvd_left (term_dvd hp)).of_dvd_right (term_dvd hd)

theorem multiplier {n : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (hq : q.Prime)
    (he : n-1=p*q) :
    ∃ b, 0<b ∧ a (n-1)=(a p).lcm (a q)*b ∧
      (a p).gcd (a q)*a (n-1)=b*(a p*a q) ∧ a (n-1)-a (n-2) ≤ (a p).lcm (a q) := by
  have h₀ := Nat.lcm_dvd (term_dvd (dvd_mul_right p q)) (term_dvd (dvd_mul_left q p))
  rw [←he] at h₀
  obtain ⟨b,hb⟩ := h₀
  have h₁ := pos (n-1) (by omega)
  have h₂ := greedy (n-1) (by omega)
  rw [show n-1-1=n-2 by omega] at h₂
  have h₃ := semi_upper hp hq
  rw [←he] at h₃
  refine ⟨b,Nat.pos_of_mul_pos_left (by rwa [←hb]),hb,?_,?_⟩
  · rw [hb,←mul_assoc,Nat.gcd_mul_lcm,mul_comm]
  exact h₂.trans (Nat.le_of_dvd (Nat.pos_of_mul_pos_right (by rwa [←hb])) h₃)

theorem residue_three (hu : a n=a (n-1)+1) (h₃ : 3∣a n)
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hb : G*a (n-1)=b*(a p*a q)) : 3∣b+G := by
  have h₀ : ¬2∣n-1 := by
    intro h
    have := (by decide : 3∣a 2).trans (term_dvd h)
    omega
  rw [he] at h₀
  have h₁ := odd_prime_mod hp (fun h => h₀ (dvd_mul_of_dvd_left h _))
  have h₂ := odd_prime_mod hq (fun h => h₀ (dvd_mul_of_dvd_right h _))
  have h₄ := congrArg (·%3) hb
  rw [Nat.mul_mod,Nat.mul_mod b,Nat.mul_mod (a p),h₁,h₂,show a (n-1)%3=2 by omega] at h₄
  omega

theorem strict_multiplier (hu : a n=a (n-1)+1) (h₃ : 3∣a n)
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hc : (a (p-1)).Coprime (a q))
    (hb : (a p).gcd (a q)*a (n-1)=b*(a p*a q)) : (a p).gcd (a q)<b := by
  have h₀ : ¬2∣p := by
    intro hh
    have h₁ : 2∣n-1 := by rw [he];exact dvd_mul_of_dvd_left hh _
    have := (by decide : 3∣a 2).trans (term_dvd h₁)
    omega
  have h₁ := odd_prime_mod hp h₀
  have h₂ : ¬3∣(a p).gcd (a q) := fun h => by
    have := h.trans (Nat.gcd_dvd_left ..);omega
  have h₃' := residue_three hu h₃ hp hq he hb
  have h₄ := previous_product hp (by have := hp.two_le;omega) hq.pos hc
  rw [←he] at h₄
  have h₅ := Nat.mul_le_mul_left ((a p).gcd (a q)) h₄
  rw [hb] at h₅
  have := Nat.le_of_mul_le_mul_right h₅ (Nat.mul_pos (pos p hp.pos) (pos q hq.pos))
  omega

end A211384Reflect19
#print axioms A211384Reflect19.previous_product
#print axioms A211384Reflect19.multiplier
#print axioms A211384Reflect19.strict_multiplier
