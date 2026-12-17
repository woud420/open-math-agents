import A211384Reflect19Lcm
import A211384Reflect19EdgeModulus

/-!
# Exact-edge gain through the lcm of predecessor indices

Put L=lcm(p−1,q−1), and suppose C a(L)≤a(d−1). Then j>4Cg
and 5Cg²<a(p−1), with j and g the term gcds before and at p,q.
In particular, j/a(r)>4C/3 at every r|gcd(p−1,q−1).
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t k C H J W A B V : ℕ}

theorem edge_large (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) :
    a (2*d)=a (2*d-1)+1 ∧ 6∣a (2*d) ∧ 5*a (2*d-2)<4*a (2*d-1) ∧
      a (2*d-1)=4*a (d-1)+1 := by
  have h₀ := hu.2.2.2.2
  obtain ⟨_,_,hw,_,hz,hz',_⟩ := exact_before hd hu hv ha
  have h₃ := mult_eq 2 d
  rw [hv] at h₃
  have h₄ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 d))
  rw [show 2*d-2=2*(d-1) by omega,mult_eq 2 (d-1),hw]
  exact ⟨h₀,by omega,by omega,by omega⟩

theorem edge_gain (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (ho : p≤q) (hc : C*a ((p-1).lcm (q-1))≤a (d-1)) :
    let g := (a p).gcd (a q)
    let j := (a (p-1)).gcd (a (q-1))
    4*C*g<j ∧ 5*C*g^2<a (p-1) := by
  intro g j
  obtain ⟨h₀,h₁,h₂,h₃⟩ := edge_large hd hu hv ha
  obtain ⟨hg,hc',h₄,h₅,_,h₇,h₈,hx,hy⟩ := pair_lcm (by omega) h₀ h₁ h₂ hp hq he
  have h₉ := major (by omega) h₀ h₁ h₂ hp hq he ho
  have h₁₀ := Nat.mul_le_mul_right (a p) (show 25≤5*g by unfold g;omega)
  have h₁₁ : 11*j≤a (q-1) := by unfold j;unfold g at h₁₀;omega
  have h₁₂ := Nat.gcd_pos_of_pos_left (a (q-1)) (pos _ (show 0<p-1 by have := hp.two_le;omega))
  change g*a (2*d-1)=a p*a q at h₈
  rw [hx,hy] at h₈
  have h₁₃ := large_start h₅ h₁₁ h₁₂ h₇ h₈ (by decide : 1≤4)
    (C:=4*C) (by rw [mul_assoc];omega)
  rw [one_mul] at h₁₃
  have h₁₄ : 4*C*g<j := by
    apply Nat.lt_of_le_of_ne h₁₃
    intro h
    have h₁₅ : g∣j := by unfold j;rw [←h];exact dvd_mul_left ..
    have := Nat.eq_one_of_dvd_coprimes hc' (dvd_refl g) h₁₅
    unfold g at this;omega
  refine ⟨h₁₄,?_⟩
  have h₁₅ := Nat.mul_lt_mul_of_pos_right h₁₄ (show 0<5*g by unfold g;omega)
  change 5*g*j<4*a (p-1) at h₄
  nlinarith only [h₄,h₁₅]

theorem edge_strength (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (ho : p≤q) (hc : C*a ((p-1).lcm (q-1))≤a (d-1))
    (h₁ : r∣p-1) (h₂ : r∣q-1) :
    let j := (a (p-1)).gcd (a (q-1))
    4*C*(a r+3)<3*j ∧ 5*C*(a r+3)^2<9*a (p-1) := by
  intro j
  obtain ⟨h₃,h₄⟩ := edge_gain hd hu hv ha hp hq he ho hc
  have hg := (before_gcd hd hu hv ha hp hq he).1
  have h₅ := Nat.le_of_dvd (show 0<3*((a p).gcd (a q)-1) by omega)
    (edge_modulus hd hu hv ha hp hq he h₁ h₂)
  have h₇ : a r+3≤3*(a p).gcd (a q) := by omega
  constructor
  · have h₈ := Nat.mul_le_mul_left (4*C) h₇
    unfold j
    nlinarith only [h₈,h₃]
  have h₈ := Nat.mul_le_mul_left (5*C) (Nat.pow_le_pow_left h₇ 2)
  nlinarith only [h₈,h₄]

end A211384Reflect19
#print axioms A211384Reflect19.edge_gain
#print axioms A211384Reflect19.edge_strength
