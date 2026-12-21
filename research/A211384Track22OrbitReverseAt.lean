import A211384Track22OrbitReverseLimit

/-!
# Comparing a weighted predecessor to a target at any earlier term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitReverseAt (D : Nat → Nat) (n j b : Nat) :=
  orbitReverse D (n-1-j) (n-1) b

theorem orbit_reverse_at {D : Nat → Nat} (hj : 2≤j) (hn : j<n)
    (hd : ∀ i,j< i → i<n → D i=modulus i) (b : Nat) :
    a (n-1)<b ↔ a j<orbitReverseAt D n j b := by
  have he : n-1-(n-1-j)=j := by omega
  unfold orbitReverseAt
  rw [orbit_reverse_iff (D:=D) (w:=n-1-j) (by omega)
    (by intro i hi hl;exact hd _ (by omega) (by omega)),he]

theorem orbit_reverse_ratio {D : Nat → Nat} (hj : 2≤j) (hn : j<n)
    (hd : ∀ i,j< i → i<n → D i=modulus i) (hu : 0<u) (v : Nat) :
    u*a (n-1)<v ↔ a j<orbitReverseAt D n j ((v+u-1)/u) := by
  rw [←orbit_reverse_at hj hn hd, Nat.lt_iff_add_one_le, Nat.lt_iff_add_one_le,
    Nat.le_div_iff_mul_le hu,
    Nat.succ_mul, Nat.mul_comm (a (n-1))]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_reverse_at
#print axioms A211384Rounding.orbit_reverse_ratio
