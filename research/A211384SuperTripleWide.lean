import A211384SuperTripleMesh
import A211384SuperTripleFinite

/-!
# Two rows suffice when both primes exceed 252
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Seven

theorem mesh_bound (hp : 0<p) (hx : 5*x≤9*p) (hy : 9*(l*y)<10*q) :
    x*y*l<2*p*q := by
  have h₁ := Nat.mul_le_mul_right (l*y) hx
  have h₂ := Nat.mul_lt_mul_of_pos_left hy hp
  nlinarith

theorem wide (hp : 253≤p) (ho : p<q) : Plan p q := by
  obtain ⟨A,x,ha,hx,hox,h₁,h₂,h₃⟩ := left_mesh hp
  obtain ⟨y,v,hy,hv,h₄,h₅,h₆,h₇⟩ := right_mesh (hp.trans ho.le)
  have hi : A*7<2*p*q := by
    have := Nat.mul_le_mul_left (2*p) (show 7≤q by omega)
    nlinarith
  refine ⟨A,5,7,x,y,x,v,ha,smooth (by decide),smooth (by decide),hx,hy,hx,hv,
    .inr (by decide),.inr (by decide),.inl hox,.inl hox,h₁.le,?_,?_,by omega,hi,
    mesh_bound (by omega) h₃ h₆,mesh_bound (by omega) h₃ h₇,?_,?_⟩ <;> omega

theorem plans (hp : p.Prime) (hq : q.Prime) (ho : p<q) : Plan p q ∨ Special p q := by
  by_cases h : p<253
  · exact finite hp hq ho h
  exact Or.inl (wide (by omega) ho)

theorem reduction (hp : p.Prime) (hq : q.Prime) (ho : p<q)
    (he : ¬(p=2 ∧ (q=5 ∨ q=7))) (ht : 0<t) (hb : 0<B) (hr : t≤r)
    (h : Bound t B (2*(p*q*r)) p q r 1 C)
    (hg : Growth (2*(p*q*r)) r t B C) : Small (2*(p*q*r)) r B := by
  rcases plans hp hq ho with hh|hh|hh
  · exact force ht hb hr h hg hh
  · exact charts hh (by omega) hb ht hr h hg
  exact False.elim (he hh)

end Seven

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Seven.wide
#print axioms SuperGrowth.Triple.Seven.plans
#print axioms SuperGrowth.Triple.Seven.reduction
