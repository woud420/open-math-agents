import A211384Super

/-!
# The modulus of a triple controls the three main terms
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

def M (n : ℕ) := n.properDivisors.lcm a

theorem apos (hx : 0<x) : 0<a x := hx.trans_le (increasing.id_le x)

theorem two_m (hx : 3≤x) (hv : Q 2 x=2) (hw : 2 < Q 2 (x-1)) :
    a (2*x) ≤ 4*M x := by
  have h₀ := Nat.mul_le_mul_right (a (x-1)) (show 3 ≤ Q 2 (x-1) from hw)
  rw [mul_Q] at h₀
  have h₁ := increasing (show 2*(x-1)<2*x by omega)
  have h₂ := mul_Q 2 x
  rw [hv] at h₂
  have h₃ : a x = (a (x-1)/M x+1)*M x := recurrence _ hx
  have h₄ := Nat.div_mul_le_self (a (x-1)) (M x)
  by_cases hh : a (x-1)/M x+1 ≤ 2
  · have := Nat.mul_le_mul_right (M x) hh
    omega
  have := Nat.mul_le_mul_right (M x) (show 2 ≤ a (x-1)/M x by omega)
  rw [add_mul,one_mul] at h₃
  omega

theorem modulus_div (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    M (p*q*r) ∣ a (p*q)*((a (p*r)).lcm (a (q*r))) := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨m,hm⟩,hl⟩ := Nat.mem_properDivisors.mp hd
  have hm₀ : m≠1 := by rintro rfl;omega
  obtain ⟨t,ht,u,hu⟩ := Nat.exists_prime_and_dvd hm₀
  have h : p*q*r=t*(d*u) := by rw [hm,hu];ring
  have ht' : t ∣ p*q*r := ⟨_,h⟩
  rcases ht.dvd_mul.mp ht' with h₀|h₀
  · rcases ht.dvd_mul.mp h₀ with h₀|h₀
    · have he := (Nat.prime_dvd_prime_iff_eq ht hp).mp h₀
      rw [he,mul_assoc p] at h
      have hd' : d ∣ q*r := ⟨u,Nat.eq_of_mul_eq_mul_left hp.pos h⟩
      exact dvd_mul_of_dvd_right ((term_dvd hd').trans (Nat.dvd_lcm_right ..)) _
    have he := (Nat.prime_dvd_prime_iff_eq ht hq).mp h₀
    rw [he,mul_comm p q,mul_assoc q] at h
    have hd' : d ∣ p*r := ⟨u,Nat.eq_of_mul_eq_mul_left hq.pos h⟩
    exact dvd_mul_of_dvd_right ((term_dvd hd').trans (Nat.dvd_lcm_left ..)) _
  have he := (Nat.prime_dvd_prime_iff_eq ht hr).mp h₀
  rw [he,mul_comm (p*q) r] at h
  have hd' : d ∣ p*q := ⟨u,Nat.eq_of_mul_eq_mul_left hr.pos h⟩
  exact dvd_mul_of_dvd_left (term_dvd hd') _

theorem cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : a (2*(p*q*r)) ≤ G*M (p*q*r)) :
    a (2*(p*q*r))*a r ≤ G*a (p*q)*(a (p*r)*a (q*r)) := by
  have h := Nat.le_of_dvd (Nat.mul_pos (apos (Nat.mul_pos hp.pos hq.pos))
    (Nat.lcm_pos (apos (Nat.mul_pos hp.pos hr.pos)) (apos (Nat.mul_pos hq.pos hr.pos))))
    (modulus_div hp hq hr)
  have h₀ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (apos (Nat.mul_pos hp.pos hr.pos)))
    (Nat.dvd_gcd (term_dvd (dvd_mul_left r p)) (term_dvd (dvd_mul_left r q)))
  refine (Nat.mul_le_mul (hv.trans (Nat.mul_le_mul_left _ h)) h₀).trans ?_
  rw [←Nat.gcd_mul_lcm (a (p*r)) (a (q*r))]
  exact le_of_eq (by ring)

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.two_m
#print axioms SuperGrowth.Triple.cost
