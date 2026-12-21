import A211384Track22OrbitReverse
import A211384Track22StepStrict

/-!
# Strict doubling and exact values from the earlier endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitReverseLimit (D : Nat → Nat) (n w : Nat) :=
  orbitReverse D w (n-1) ((D n+1)/2)

theorem orbit_limit_iff {D : Nat → Nat} (hn : w+3≤n)
    (hd : ∀ j,n-1-w<j → j≤n → D j=modulus j) :
    2*a (n-1)<a n ↔ a (n-1-w)<orbitReverseLimit D n w := by
  unfold orbitReverseLimit
  rw [hd n (by omega) (by omega),←orbit_reverse_iff (by omega)
    (show ∀ j,n-1-w<j → j≤n-1 → D j=modulus j from fun j hj hi=>hd j hj (by omega))]
  constructor
  · intro hu
    rw [reset_large (by omega) hu] at hu
    omega
  intro hu
  have hh := Nat.le_of_dvd (positive (by omega : 0<n)) (modulus_dvd (by omega))
  omega

theorem orbit_reverse_exact {D : Nat → Nat} (hn : w+2≤n)
    (hd : ∀ j,n-w<j → j≤n → D j=modulus j) (b : Nat) :
    a n=b ↔ orbitReverse D w n b≤a (n-w) ∧ a (n-w)<orbitReverse D w n (b+1) := by
  rw [←Nat.not_lt,←orbit_reverse_iff hn hd,←orbit_reverse_iff hn hd]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_limit_iff
#print axioms A211384Rounding.orbit_reverse_exact
