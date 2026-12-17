import A211384Reflect19EdgeGain
import A211384Bit19Verified

/-!
# Uniform consequences for the common part of p−1 and q−1

For r dividing p−1 and q−1, the ratio of the term gcd
j=gcd(a(p−1),a(q−1)) to a(r) exceeds 4·30^k/3 whenever 2·4^k≤r.
The same growth gives a quantitative upper bound on a(r).
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t k C H J W A B V : ℕ}

theorem common_multiple (hp : 1<p) (hq : 1<q) (he : n-1=p*q)
    (h₁ : r∣p-1) (h₂ : r∣q-1) :
    r*(p-1).lcm (q-1)≤n-2 ∧ p-1≤(p-1).lcm (q-1) := by
  have hr := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (q-1) (by omega))
    (Nat.dvd_gcd h₁ h₂)
  have h₀ := Nat.mul_le_mul_right ((p-1).lcm (q-1)) hr
  rw [Nat.gcd_mul_lcm] at h₀
  have h₃ := Nat.mul_le_mul_left (p-1) (Nat.sub_le q 1)
  rw [Nat.sub_mul p 1 q,one_mul] at h₃
  exact ⟨by omega,Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left ..)⟩

theorem lcm_iterate (hm : 10 ≤ m) (hl : 4^k*m≤n) : 30^k*a m≤a n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero,one_mul] at hl ⊢
    exact increasing.monotone hl
  | succ k ih =>
    have h₀ := Nat.le_mul_of_pos_left m (show 0<4^k by positivity)
    have h₁ := A211384Bit19.thirty (hm.trans h₀)
    rw [pow_succ',mul_assoc] at hl
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih le_rfl)).trans (h₁.trans (increasing.monotone hl))

theorem previous_common (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (ho : p≤q)
    (h₁ : r∣p-1) (h₂ : r∣q-1) (hk : 4^k≤r) :
    let g := (a p).gcd (a q)
    let j := (a (p-1)).gcd (a (q-1))
    5*30^k*g<4*j ∧ 25*30^k*g^2<16*a (p-1) := by
  have h₀ : ¬2∣n-1 := by
    intro hh
    have := (show 3∣a 2 by decide).trans (term_dvd hh)
    omega
  have h₃ := (large_previous hn hu h₆ hj h₀ hp hq he ho).1
  have h₄ := common_multiple hp.one_lt hq.one_lt he h₁ h₂
  exact five_four_lcm hn hu h₆ hj hp hq he ho
    (lcm_iterate (by omega) ((Nat.mul_le_mul_right _ hk).trans h₄.1))

theorem common_gain (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (ho : p≤q) (h₁ : r∣p-1) (h₂ : r∣q-1) (hk : 2*4^k≤r) :
    let j := (a (p-1)).gcd (a (q-1))
    a r∣j ∧ 4*30^k*(a r+3)<3*j ∧ 5*30^k*(a r+3)^2<9*a (p-1) := by
  intro j
  have h₀ := (semiprime_floor hd hu hv ha hp hq he ho).1
  have h₃ := common_multiple hp.one_lt hq.one_lt he h₁ h₂
  have h₄ := (Nat.mul_le_mul_right _ hk).trans h₃.1
  rw [mul_assoc] at h₄
  refine ⟨Nat.dvd_gcd (term_dvd h₁) (term_dvd h₂),?_⟩
  exact edge_strength hd hu hv ha hp hq he ho (lcm_iterate (by omega) (by omega)) h₁ h₂

end A211384Reflect19
#print axioms A211384Reflect19.previous_common
#print axioms A211384Reflect19.common_gain
