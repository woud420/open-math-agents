import A211384Reflect19Joint
import A211384Reflect19Common

/-!
# Joint upper bound at the exceptional identity

For r | gcd(p−1,q−1), s | gcd(p−1,q+1), and 2·4^k ≤ r,
one has 25·30^k(a(r)+3)a(s) < 18a(p−1). Neither s nor r
is assumed even or equal to the respective gcd.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t k C H J W A B V : ℕ}

private theorem edge_numeric (hg : 5≤G) (ha : A+3≤3*G) (hk : 5*G<4*K)
    (hj : 4*C*G<J) (hd : K*J*H≤(G+1)*X) (h₀ : 0<H) :
    25*C*(A+3)*H<18*X := by
  have h₁ := Nat.mul_lt_mul_of_pos_right hj (show 0<5*G by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_right hk (show 0<J by omega)
  have h₃ : 5*C*G*G<K*J := by nlinarith only [h₁,h₂]
  have h₄ := (Nat.mul_lt_mul_of_pos_right h₃ h₀).trans_le hd
  have h₅ := Nat.mul_le_mul_right X (show 5*(G+1)≤6*G by omega)
  have h₇ := Nat.mul_le_mul (Nat.mul_le_mul_left (25*C) ha) (Nat.le_refl (H*G))
  apply Nat.lt_of_mul_lt_mul_right (a:=G)
  nlinarith only [h₄,h₅,h₇]

theorem joint_cost (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (ho : p≤q) (hc : C*a ((p-1).lcm (q-1))≤a (d-1))
    (h₁ : r∣p-1) (h₂ : r∣q-1) (h₃ : H∣a (p-1)) (h₄ : H∣a (2*d)) :
    25*C*(a r+3)*H<18*a (p-1) := by
  obtain ⟨h₅,h₇,h₈,_⟩ := edge_large hd hu hv ha
  obtain ⟨_,_,h₉⟩ := joint_divisor (by omega) h₅ h₇ h₈ hp hq he h₃ h₄
  have hx := pos _ (show 0<p-1 by have := hp.two_le;omega)
  have h₁₀ := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) hx) h₉
  have hg := (before_gcd hd hu hv ha hp hq he).1
  have h₁₁ := Nat.le_of_dvd (show 0<3*((a p).gcd (a q)-1) by omega)
    (edge_modulus hd hu hv ha hp hq he h₁ h₂)
  have hk := (all_splits (by omega) h₅ h₇ h₈ hp hq he).2.2.2.1
  have hj := (edge_gain hd hu hv ha hp hq he ho hc).1
  exact edge_numeric hg (by omega) hk hj h₁₀ (Nat.pos_of_dvd_of_pos h₃ hx)

theorem two_alignments (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (ho : p≤q) (hk : 2*4^k≤r)
    (h₁ : r∣p-1) (h₂ : r∣q-1) (h₃ : s∣p-1) (h₄ : s∣q+1) :
    25*30^k*(a r+3)*a s<18*a (p-1) := by
  have h₀ := (semiprime_floor hd hu hv ha hp hq he ho).1
  have h₅ := common_multiple hp.one_lt hq.one_lt he h₁ h₂
  have h₇ := (Nat.mul_le_mul_right _ hk).trans h₅.1
  rw [mul_assoc] at h₇
  have h₈ := Nat.dvd_add (dvd_mul_of_dvd_left h₃ q) h₄
  rw [Nat.sub_mul,one_mul,show p*q-q+(q+1)=2*d by
    have := Nat.le_mul_of_pos_left q hp.pos;omega] at h₈
  exact joint_cost hd hu hv ha hp hq he ho (lcm_iterate (by omega) (by omega))
    h₁ h₂ (term_dvd h₃) (term_dvd h₈)

end A211384Reflect19
#print axioms A211384Reflect19.joint_cost
#print axioms A211384Reflect19.two_alignments
