import A211384Odd20Hub
import A211384GrowthTripleHighFloors
import A211384GrowthTripleProducts

namespace A211384Odd21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


/-- Replace an odd prime by its even predecessor before applying the mixed quotient bound. -/
theorem prime_shifted (he : ¬Decrease n) (hx : 0<x) (ho : ¬2∣x)
    (_hp : p.Prime) (hp' : 3≤p) (hl : x*p ≤ n)
    (hm : 1< m) (hs : m ∣ p-1) :
    a (m*x)*a (p-1)<a m*a (x*p) := by
  obtain ⟨u,hu⟩ := hs
  have h₀ : x*(p-1)<x*p := Nat.mul_lt_mul_of_pos_left (by omega) hx
  have h₁ : x*u*m=x*(p-1) := by rw [hu];ring
  have h₂ : 0<u := Nat.pos_of_mul_pos_left (show 0< m*u by omega)
  have h₃ := super he hx h₂ hm (.inl ho) (h₁.trans_lt (h₀.trans_le hl))
  rw [h₁,mul_comm x m,mul_comm u m,←hu,mul_comm _ (a m)] at h₃
  exact h₃.trans_lt (Nat.mul_lt_mul_of_pos_left (increasing h₀) (pos _ (by omega)))

theorem prime_gain (he : ¬Decrease n) (hx : 0<x) (ho : ¬2∣x)
    (hp : p.Prime) (hp' : 3≤p) (hl : x*p ≤ n) :
    a (2*x)*a p < 4*a (x*p) := by
  have h₀ := prime_shifted he hx ho hp hp' hl (by decide : 1<2)
    (by have := hp.eq_two_or_odd;omega)
  rw [show a 2=3 by decide] at h₀
  have h₁ := increasing.monotone (show 2≤p-1 by omega)
  rw [show a 2=3 by decide] at h₁
  have h₂ := Nat.mul_le_mul_left (a (2*x)) (show 3*a p ≤ 4*a (p-1) by
    rw [OMA.A211384.prime_increment p hp' hp];omega)
  rw [mul_left_comm,mul_left_comm _ 4] at h₂
  omega

theorem odd_gain (he : ¬Decrease n) (hx : 0<x) (ho : ¬2∣x)
    (hy : 1<y) (ho' : ¬2∣y) (hl : x*y<n) :
    a (2*x)*a y < 4*a (x*y) := by
  obtain ⟨p,hp,v,hv⟩ := Nat.exists_prime_and_dvd (by omega : y≠1)
  have hv' := Nat.pos_of_mul_pos_left (show 0<p*v by omega)
  have hp' : 3≤p := by
    have : p≠2 := by rintro rfl;exact ho' ⟨v,hv⟩
    have := hp.two_le
    omega
  have h₀ := prime_gain he hx ho hp hp'
    ((Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega : 0<y) ⟨v,hv⟩)).trans hl.le)
  have h₁ : x*v*p=x*y := by rw [hv];ring
  have h₂ := super he hx hv' hp.one_lt (.inl ho) (h₁.trans_lt hl)
  rw [h₁,mul_comm v p,←hv] at h₂
  apply Nat.lt_of_mul_lt_mul_right (a:=a p)
  calc
    _ = (a (2*x)*a p)*a y := by ring
    _ < (4*a (x*p))*a y := Nat.mul_lt_mul_of_pos_right h₀ (pos _ (by omega))
    _ ≤ 4*a (x*y)*a p := by rw [mul_assoc,mul_assoc]; exact Nat.mul_le_mul_left _ h₂

theorem weight_gain (he : ¬Decrease n) (hp : p.Prime) (hq : q.Prime)
    (hp' : 3≤p) (hq' : 3≤q) (hl : p*q≤n) :
    mult 2 p * Nat.gcd (a p) (a q) < 4*weight (p*q) := by
  have h₀ := prime_gain he hp.pos (by have := hp.eq_two_or_odd;omega) hq hq' hl
  have h₁ : 3≤p*q := hp'.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have h₂ := Nat.le_of_dvd (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos)) (semi_upper hp hq)
  apply Nat.lt_of_mul_lt_mul_right (a:=Nat.lcm (a p) (a q))
  calc
    _ = a (2*p)*a q := by rw [mul_assoc,Nat.gcd_mul_lcm,mult_eq 2 p,mul_assoc]
    _ < 4*a (p*q) := h₀
    _ = 4*weight (p*q)*M (p*q) := by rw [mul_assoc,mul_comm (weight _),weight_eq h₁]
    _ ≤ _ := Nat.mul_le_mul_left _ h₂

end A211384Odd21
#print axioms A211384Odd21.prime_shifted
#print axioms A211384Odd21.prime_gain
#print axioms A211384Odd21.odd_gain
#print axioms A211384Odd21.weight_gain
