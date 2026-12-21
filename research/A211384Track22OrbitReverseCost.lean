import A211384Track22OrbitReverseAt

/-!
# The exact cost of the successive reverse remainders
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitReverseCost (D : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | w+1, n, b => 1+(b-1)%D n + orbitReverseCost D w (n-1) (roundTo (b-1) (D n))

theorem orbit_reverse_cost (D : Nat → Nat) (w n b : Nat) :
    0<orbitReverse D w n b →
    orbitReverse D w n b+orbitReverseCost D w n b=b := by
  induction w generalizing n b with
  | zero => intro _;rfl
  | succ w ih =>
    rw [orbitReverse,orbitReverseCost]
    intro hh
    have h₁ := ih _ _ hh
    have h₂ : roundTo (b-1) (D n)+(b-1)%D n=b-1 := by
      rw [roundTo,Nat.mul_comm,Nat.div_add_mod]
    omega

theorem orbit_reverse_charge (D : Nat → Nat) (w n b : Nat) :
    w≤orbitReverseCost D w n b := by
  induction w generalizing n b with
  | zero => exact Nat.zero_le _
  | succ w ih =>
    rw [orbitReverseCost]
    have := ih (n-1) (roundTo (b-1) (D n))
    omega

theorem orbit_reverse_paid {D : Nat → Nat} (hn : w+2≤n)
    (hd : ∀ j,n-w<j → j≤n → D j=modulus j) (hb : a n<b) :
    a (n-w)+orbitReverseCost D w n b<b := by
  have hl := (orbit_reverse_iff hn hd b).mp hb
  have hu := orbit_reverse_cost D w n b (Nat.zero_lt_of_lt hl)
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_reverse_cost
#print axioms A211384Rounding.orbit_reverse_charge
#print axioms A211384Rounding.orbit_reverse_paid
