import A211384EdgeSemiReset

/-!
# The large common divisor forced by an odd semiprime before a bad double
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Global
variable {p q d : ℕ}

theorem odd_prime_mod (hp : p.Prime) (ho : ¬2∣p) : a p%3=1 := by
  have := hp.two_le
  have := even_three (show 2∣p-1 by omega)
  rw [OMA.A211384.prime_increment p (by omega) hp]
  omega

theorem before_gcd (hd : 3 ≤ d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q) :
    let g := (a p).gcd (a q)
    5 ≤ g ∧ g%6=5 ∧ a p=g*mult p q ∧ mult p q%6=5 ∧
      (a p).Coprime 6 ∧ (a q).Coprime 6 := by
  intro g
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄⟩ := exact_before hd hu hv ha
  rw [he] at h₂ h₃ h₄
  have h₅ := (semi_exact hp hq h₂).2
  rw [mul_comm] at h₅
  have h₆ := h₄.of_dvd_left (term_dvd (dvd_mul_right p q))
  have h₇ := h₄.of_dvd_left (term_dvd (dvd_mul_left q p))
  have h₈ : ¬2∣p*q := by omega
  have h₉ := odd_prime_mod hp (fun h => h₈ (dvd_mul_of_dvd_left h _))
  have h₁₀ := odd_prime_mod hq (fun h => h₈ (dvd_mul_of_dvd_right h _))
  have h₁₁ := (Nat.gcd_mul_lcm (a p) (a q))
  rw [←(semi_exact hp hq h₂).1, h₂, h₃] at h₁₁
  have h₁₂ : g%3=2 := by
    have hx := congrArg (· % 3) h₁₁
    rw [Nat.mul_mod,Nat.mul_mod (a p),h₉,h₁₀,show (4*a (d-1)+1)%3=2 by omega] at hx
    unfold g;omega
  have h₁₃ : ¬2∣a p := fun h =>
    absurd (Nat.eq_one_of_dvd_coprimes h₆ h (by decide)) (by decide)
  change g*mult p q=a p at h₅
  have h₁₄ : ¬2∣g := fun h => h₁₃ (h.trans (Nat.gcd_dvd_left ..))
  have h₁₅ : ¬2∣mult p q := fun h =>
    h₁₃ (by rw [←h₅];exact dvd_mul_of_dvd_right h _)
  have h₁₆ := congrArg (· % 3) h₅
  rw [Nat.mul_mod,h₁₂,h₉] at h₁₆
  exact ⟨by omega,by omega,h₅.symm,by omega,h₆,h₇⟩

end A211384Edge
#print axioms A211384Edge.before_gcd
