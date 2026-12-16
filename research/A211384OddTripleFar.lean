import A211384OddTripleBase

/-!
# Growth over an odd interval preceding an odd triple
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

theorem drop_bound (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) :
    shared p q r*(a (2*(p*q*r))*a r) ≤ 4*part p q r*(a (p*r)*a (q*r)) := by
  have hh : a (2*(p*q*r)) ≤ 4*M (p*q*r) := by
    have hi : 8≤p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    rw [mult_eq 2 (p*q*r),hv]
    rcases (drop_two hi hv hw).2.1 with h|h <;> omega
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)).trans
  rw [part_eq hp hq hr,mult_eq p r,mult_eq q r,Nat.lcm_mul_right]
  calc
    _ = 4*part p q r*(shared p q r*(mult p r).lcm (mult q r))*(a r)^2 := by ring
    _ ≤ _ := by rw [shared,Nat.gcd_mul_lcm];exact le_of_eq (by ring)

theorem no_two (hx : ¬2∣x) (hy : ¬2∣y) : ¬2∣x*y :=
  fun h => (Nat.prime_two.dvd_mul.mp h).elim hx hy

theorem odd_interval (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hπ : ¬2∣p) (hr' : ¬2∣r)
    (hl : 0<l) (hx : 0<x) (hy : 0<y) (hl' : ¬2∣l) (hx' : ¬2∣x) (hy' : ¬2∣y)
    (ho : ¬p∣l) (hc : ∀ t, t.Prime → t∣x → ¬t∣y)
    (h₀ : p*l<2*(p*q)) (h₁ : x*y*l<2*(p*q)) (h₂ : q≤y*l)
    (he : ¬Below (2*(p*q*r)) r) :
    shared p q r*a (x*l*r) ≤ 4*part p q r*a (p*l*r) := by
  have h := drop_bound hp hq hr hv hw
  have hz := hr.one_lt.trans_le (Nat.le_mul_of_pos_left _ hl)
  have hh := odd_super he dvd_rfl hr.one_lt hp.pos hl (no_two (no_two hπ hl') hr')
    (by rw [←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right h₀ hr.pos)
    (by intro t ht het; rwa [(Nat.prime_dvd_prime_iff_eq ht hp).mp het])
  have hh' := odd_super he (dvd_mul_left r l) hz hx hy
    (no_two (no_two hx' hy') (no_two hl' hr'))
    (by rw [←mul_assoc 2,←mul_assoc (x*y)]; exact Nat.mul_lt_mul_of_pos_right h₁ hr.pos) hc
  have hy₀ := Nat.mul_pos (Nat.mul_pos hy hl) hr.pos
  have hy₁ := increasing.monotone (Nat.mul_le_mul_right r h₂)
  rw [←mul_assoc x l,←mul_assoc y l,←mul_assoc (x*y) l] at hh'
  have hh₁ := hh'.trans (Nat.mul_le_mul_right _ (increasing.monotone
    (show x*y*l*r ≤ 2*(p*q*r) by rw [←mul_assoc 2];exact Nat.mul_le_mul_right r h₁.le)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (Nat.mul_pos hp.pos hr.pos))
    (Nat.mul_pos (pos _ hy₀) (pos _ hr.pos)))
  calc
    _ = shared p q r*(a (x*l*r)*a (y*l*r))*(a (p*r)*a r) := by ring
    _ ≤ shared p q r*(a (2*(p*q*r))*a (l*r))*(a (p*r)*a r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh₁)
    _ = shared p q r*(a (2*(p*q*r))*a r)*(a (p*r)*a (l*r)) := by ring
    _ ≤ 4*part p q r*(a (p*r)*a (q*r))*(a (p*l*r)*a r) := Nat.mul_le_mul h hh
    _ ≤ 4*part p q r*(a (p*r)*a (y*l*r))*(a (p*l*r)*a r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy₁))
    _ = _ := by ring

end A211384OddTriple
#print axioms A211384OddTriple.odd_interval
