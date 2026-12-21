import A211384Track22OrbitJunctionRise

/-!
# Parity at the half index when the predecessor is three times a prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_odd (hl : d=3*j+2) (hs : a (2*d)=a (2*d-1)+1) :
    ¬2∣a d ∧ ¬2∣Q 2 d ∧ ¬2∣d ∧ ¬2∣j ∧ 4∣a (d-2) := by
  have hm := divides (by omega : 3∣2*d-1)
  have hh := divides (by omega : 3∣d-2)
  rw [show a 3=4 by decide] at hm hh
  have hn : ¬2∣a (2*d) := by omega
  have hd : ¬2∣a d := fun he => hn (Nat.dvd_trans he (divides (Nat.dvd_mul_left ..)))
  have hu : ¬2∣Q 2 d := by
    intro hv
    apply hn
    rw [←quot]
    exact Nat.dvd_trans hv (Nat.dvd_mul_right ..)
  have hi : ¬2∣d := by
    intro he
    have ha := divides (by omega : 4∣2*d)
    rw [show a 4=6 by decide] at ha
    omega
  exact ⟨hd,hu,hi,by omega,hh⟩

theorem orbit_junction_even (hd : ¬2∣d) (hq : ¬2∣Q 2 (d-1)) :
    6∣a (d-1) := by
  have hi := divides (by omega : 4∣2*(d-1))
  rw [show a 4=6 by decide,←quot] at hi
  have hu := (twoPrime.coprime_of_not_dvd hq).dvd_of_dvd_mul_left
    (Nat.dvd_trans (by decide : 2∣6) hi)
  have hv := divides (by omega : 2∣d-1)
  rw [show a 2=3 by decide] at hv
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_odd
#print axioms A211384Rounding.orbit_junction_even
