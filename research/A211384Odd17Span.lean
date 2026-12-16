import A211384Odd17Slots

/-!
# An interval containing any slightly rounded tripling
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Odd17
open A211384GrowthTriple A211384Short.Triple
variable {p q r n m x y z t k u v d N G C B : ℕ}

theorem span (hp : 5≤p) (ho : ¬2∣p) (hq : 97≤q) (hs : 7849≤p*q)
    (hr : 1<r) (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C) :
    ∃ u v, p*q*r≤5*u ∧ 301*u≤100*v ∧ v<2*(p*q*r) ∧
      G^2*a v ≤ C^2*a u := by
  obtain ⟨x,u,v,hx,hu,hv,hl,hl',ht,ht',hw,hf,hu',hv'⟩ := slots hp ho hq hs
  have hr' : 0<r := by omega
  have hn := Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)) hr'
  have h₁ := interval he h (by omega) hr hu hx (by decide : 0<5)
    (.inl ho) (.inr (by decide))
    ((Nat.mul_le_mul_right r (Nat.mul_le_mul_left p hu')).trans_lt (by omega))
    (by rw [←mul_assoc 2,←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right ht hr') hl
  have h₂ := interval he h (by omega) hr hv hx (by decide : 0<3)
    (.inl ho) (.inr (by decide))
    ((Nat.mul_le_mul_right r (Nat.mul_le_mul_left p hv')).trans_lt (by omega))
    (by rw [←mul_assoc 2,←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right ht' hr') hl'
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ (increasing.monotone (Nat.mul_le_mul_right _ hw)))
  refine ⟨p*u*r,x*v*r,?_,?_,?_,?_⟩
  · rw [←mul_assoc 5, mul_left_comm 5]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
  · rw [←mul_assoc 301,←mul_assoc 100]
    exact Nat.mul_le_mul_right _ hf
  · rw [←mul_assoc 2,←mul_assoc 2]
    have hh := Nat.mul_le_mul_right v (Nat.le_mul_of_pos_right x (by decide : 0<3))
    exact Nat.mul_lt_mul_of_pos_right (hh.trans_lt ht') hr'
  calc
    _ = G*(G*a (x*v*r)) := by ring
    _ ≤ G*(C*a (x*u*r)) := Nat.mul_le_mul_left _ h₃
    _ = C*(G*a (x*u*r)) := by ring
    _ ≤ C*(C*a (p*u*r)) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring

theorem place (hu : 0<u) (ht : 1<t) (he : ¬Decrease N) (hv : v<N)
    (hz : u≤k*t) (hl : 3*(k*t)<v) : mult 3 t*a u < a v := by
  have hk := Nat.pos_of_mul_pos_right (hu.trans_le hz)
  have hm := mono_product he (by decide : 0<3) ht hk (.inl (by decide))
    (by rw [mul_assoc];exact hl.trans hv)
  exact (Nat.mul_le_mul hm (increasing.monotone hz)).trans_lt
    (by rw [←mult_eq];exact increasing hl)

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.span
#print axioms A211384Short.Odd17.place
