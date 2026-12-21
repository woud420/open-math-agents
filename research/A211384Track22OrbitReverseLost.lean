import A211384Track22OrbitReverseCost

/-!
# A lost target stays lost through the rest of the reverse computation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_reverse_prefix (D : Nat → Nat) (w j n b : Nat) :
    orbitReverse D (w+j) n b =
      orbitReverse D w (n-j) (orbitReverse D j n b) := by
  induction j generalizing n b with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,orbitReverse,ih]
    simp only [orbitReverse]
    rw [show n-1-j=n-(j+1) by omega]

theorem orbit_reverse_mono (D : Nat → Nat) (w n : Nat) (hu : u≤v) :
    orbitReverse D w n u≤orbitReverse D w n v := by
  induction w generalizing n u v with
  | zero => exact hu
  | succ w ih =>
    rw [orbitReverse,orbitReverse]
    exact ih _ (Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega)))

theorem orbit_reverse_lost (D : Nat → Nat) (hj : j≤w) (n b : Nat)
    (he : orbitReverse D j n (b+1)≤orbitReverse D j n b) :
    orbitReverse D w n (b+1)≤orbitReverse D w n b := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hj
  rw [hd,Nat.add_comm j,orbit_reverse_prefix,orbit_reverse_prefix D d j n b]
  exact orbit_reverse_mono D d _ he

end A211384Rounding
#print axioms A211384Rounding.orbit_reverse_prefix
#print axioms A211384Rounding.orbit_reverse_mono
#print axioms A211384Rounding.orbit_reverse_lost
