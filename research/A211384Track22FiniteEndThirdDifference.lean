import A211384Track22FiniteEndThirdTriple

/-!
# A common gcd correction for the third multiplicative difference
-/
namespace A211384Rounding

variable {q z r s t u x y b c : Nat}

def upperTriple (r s t u : Nat) :=
  a (r*(s*(t*u)))*a (r*u)*a (s*u)*a (t*u)

def lowerTriple (r s t u : Nat) :=
  a u*a (r*(s*u))*a (r*(t*u))*a (s*(t*u))

def tripleGcd (r s t u : Nat) :=
  Nat.gcd (Q r u) (Nat.gcd (Q s u) (Q t u))

theorem end_triple_gcd (hr : 1<r) (hs : 1<s) (ht : 1<t) (hu : 0<u)
    (hd : H r s (t*u)∣H r s u) (he : H r t (s*u)∣H r t u) :
    upperTriple r s t u ∣ tripleGcd r s t u * lowerTriple r s t u := by
  have hi := end_triple_cost hr hs ht hu hd
  have hj := end_triple_cost hr ht hs hu he
  rw [Nat.mul_left_comm t s,Nat.mul_right_comm (_*_) (a (t*u)),Nat.mul_assoc (a u),
    Nat.mul_comm (a (r*(t*u))) (a (r*(s*u))),←Nat.mul_assoc (a u)] at hj
  have hg := Nat.dvd_gcd hi hj
  rw [Nat.gcd_mul_right] at hg
  apply Nat.dvd_trans hg
  apply Nat.mul_dvd_mul_right
  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
    (Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
      (Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)))

theorem end_shifted_gcd (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x)
    (hc : ∀ d, IsPrime d → d∣r*(s*(t*x)) → d=r ∨ d=s ∨ d=t)
    (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x))))
    (hm : a (q*(r*(s*(t*x))))=modulus (q*(r*(s*(t*x))))) :
    upperTriple r s t (q*x)∣tripleGcd r s t (q*x)*lowerTriple r s t (q*x) := by
  have hq' := hq.large
  apply end_triple_gcd hr.large hs.large ht.large (Nat.mul_pos (by omega) hx)
  · rw [Nat.mul_left_comm t q]
    exact end_triple_inherit hq hr hs ht hx hc hz hm
  rw [Nat.mul_left_comm s t] at hc hz hm
  rw [Nat.mul_left_comm s q]
  exact end_triple_inherit hq hr ht hs hx (by
    intro d hd he
    rcases hc d hd he with h|h|h <;> omega) hz hm

theorem end_triple_price (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x)
    (hc : ∀ d, IsPrime d → d∣r*(s*(t*x)) → d=r ∨ d=s ∨ d=t)
    (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x))))
    (hm : a (q*(r*(s*(t*x))))=modulus (q*(r*(s*(t*x)))))
    (hb : Q 2 (q*(r*(s*(t*x))))≤b) :
    a (2*(q*(r*(s*(t*x)))))*a (r*(q*x))*a (s*(q*x))*a (t*(q*x)) ≤
      b*(tripleGcd r s t (q*x)*lowerTriple r s t (q*x)) := by
  have hq' := hq.large
  have hr' := hr.large
  have hs' := hs.large
  have ht' := ht.large
  have hu := Nat.mul_pos (by omega : 0<q) hx
  have hh : 0<tripleGcd r s t (q*x) := Nat.gcd_pos_of_pos_left _ (q_pos (by omega) hu)
  have hv : 0<lowerTriple r s t (q*x) := by
    unfold lowerTriple
    have h₁ := Nat.mul_pos (by omega : 0<s) hu
    have h₂ := Nat.mul_pos (by omega : 0<t) hu
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (positive hu) (positive
      (Nat.mul_pos (by omega) h₁))) (positive (Nat.mul_pos (by omega) h₂)))
      (positive (Nat.mul_pos (by omega) h₂))
  have he := Nat.le_of_dvd (Nat.mul_pos hh hv) (end_shifted_gcd hq hr hs ht hx hc hz hm)
  have hd := Nat.mul_le_mul hb he
  rw [upperTriple,Nat.mul_left_comm t q,Nat.mul_left_comm s q (t*x),
    Nat.mul_left_comm r q (s*(t*x)),←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc,quot] at hd
  rwa [Nat.mul_left_comm t q]

end A211384Rounding
#print axioms A211384Rounding.end_triple_gcd
#print axioms A211384Rounding.end_shifted_gcd
#print axioms A211384Rounding.end_triple_price
