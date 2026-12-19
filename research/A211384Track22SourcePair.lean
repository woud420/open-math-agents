import A211384Track22EdgeTriple

/-!
# Comparing products of the two side moduli by pairs of earlier terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def inherited (p q z : Nat) :=
  residual (modulus (p*z)*modulus (q*z)) (a z*modulus (p*q*z))

theorem inherited_spec (p q z b : Nat) :
    inherited p q z∣b ↔ modulus (p*z)*modulus (q*z)∣b*(a z*modulus (p*q*z)) :=
  residual_spec (Nat.mul_pos (modulus_pos _) (modulus_pos _))

theorem inherited_pos (p q z : Nat) : 0<inherited p q z :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos (modulus_pos _) (modulus_pos _))

theorem modulus_scaled (hx : 0<x) (hn : 1<n)
    (hh : ∀ i, 0<i → i<n → i∣n → a i*x∣b) : modulus n*x∣b := by
  have hi : x∣b := Nat.dvd_trans (Nat.dvd_mul_left ..) (hh 1 (by decide) hn (Nat.one_dvd _))
  have he : b/x*x=b := Nat.div_mul_cancel hi
  have hm : modulus n∣b/x := by
    apply (part_spec _ _ _).mpr
    intro i hp hl hd
    apply Nat.dvd_of_mul_dvd_mul_right hx
    rw [he]
    exact hh i hp hl hd
  exact Nat.dvd_trans (Nat.mul_dvd_mul_right hm x) (by rw [he];exact Nat.dvd_refl _)

def pairDebt (p q z i j : Nat) := residual (a i*a j) (a z*modulus (p*q*z))

theorem inherited_pairs (hp : 1<p) (hq : 1<q) (hz : 0<z) :
    inherited p q z∣b ↔
    ∀ i j, 0<i → i<p*z → i∣p*z → 0<j → j<q*z → j∣q*z → pairDebt p q z i j∣b := by
  rw [inherited_spec]
  constructor
  · intro hd i j hi hl hv hj hm hw
    apply (residual_spec (Nat.mul_pos (positive hi) (positive hj))).mpr
    exact Nat.dvd_trans (Nat.mul_dvd_mul ((part_spec _ _ _).mp (Nat.dvd_refl _) i hi hl hv)
      ((part_spec _ _ _).mp (Nat.dvd_refl _) j hj hm hw)) hd
  intro hh
  apply modulus_scaled (modulus_pos _) (by have := lt_index hp hz;omega)
  intro i hi hl hv
  rw [Nat.mul_comm]
  apply modulus_scaled (positive hi) (by have := lt_index hq hz;omega)
  intro j hj hm hw
  rw [Nat.mul_comm]
  exact (residual_spec (Nat.mul_pos (positive hi) (positive hj))).mp
    (hh i j hi hl hv hj hm hw)

end A211384Rounding
#print axioms A211384Rounding.inherited_spec
#print axioms A211384Rounding.inherited_pos
#print axioms A211384Rounding.modulus_scaled
#print axioms A211384Rounding.inherited_pairs
