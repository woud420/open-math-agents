import A211384Track22FiniteOrbitJunction

/-!
# The only survivor of the short block test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_survivor (hj : 9 ≤ j) (hq : IsPrime q)
    (he : q = 2*j+1) (hl : d = 3*j+2) (hs : a (2*d) = a (2*d-1)+1)
    (hu : Q 2 (3*j) ≤ Q 2 d) (hv : Q 3 q ≤ Q 3 (q-1))
    (hm : 3*a (3*j) < 14*a (q-1)) (hb : Q 3 (q-1) ≤ a (q-1))
    (ht : Q 2 j ≤ Q 2 (3*j)) (hn : ¬Earlier (2*d)) :
    IsPrime d ∧ a d + a j = 3*a q ∧ ¬IsPrime j ∧ ¬7∣j ∧ ¬9∣j ∧ ¬7∣d-1 ∧ ¬8∣d-1 ∧
    a j%3=2 ∧ Q 2 j%12=3 ∧ Q 3 j+1=3*Q 2 j ∧ Q 3 j%12=8 ∧
    Q 2 (d-1)=Q 2 j ∧ a (d-1)%4=2 ∧ a (2*(d-1))%4=2 := by
  have hd := orbit_junction_exception hj hq he hl hs hu hv hm hn
  have ha := (orbit_junction_low hq (by omega) he hl hs hu hv hm).1
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := orbit_junction_pin (by omega) hq (by omega) he hl hs hu hv hb ha hd ht
  exact ⟨hd,h₁,h₂,h₃,h₄,h₅,h₆,orbit_junction_prime (by omega) hq (by omega) he hl hs hu hv hb ha hd ht⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_survivor
