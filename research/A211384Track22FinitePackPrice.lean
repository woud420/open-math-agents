import A211384Track22FinitePackBox
import A211384Track22HalvingPair

/-!
# Bounding the odd prime by the two doubling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem pack_ceiling_price (hz : 26≤z) (hu : 0<u)
    (hj : u*a z≤v*a (z-1)) : 2*u*packCeiling z<Q 2 z*v := by
  have hp := positive (by omega : 0<z-1)
  have hq := positive (by omega : 0<2*z)
  have hl := Nat.div_mul_le_self (a (2*z)-1) (2*a (z-1))
  change packCeiling z*(2*a (z-1))≤_ at hl
  have hh := Nat.mul_lt_mul_of_pos_left (by omega : packCeiling z*(2*a (z-1))<a (2*z)) hu
  rw [←quot 2 z,Nat.mul_left_comm u (Q 2 z)] at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [Nat.mul_assoc (Q 2 z), show 2*u*packCeiling z*a (z-1)=u*(packCeiling z*(2*a (z-1))) by ac_rfl]
  exact Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left _ hj)

theorem Peak.pack_box_pair (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) (hc : ¬ThreeDistinct z) :
    2*packCeiling z<Q 2 z*Q 2 (q*z) ∧ q<packBox ((Q 2 z*Q 2 (q*z)-1)/2) := by
  have hh := pack_ceiling_price hz (by decide : 0<1)
    (by rw [Nat.one_mul];exact (h.binary_price hw hz hb hs hf hc).1 :
      1*a z≤Q 2 (q*z)*a (z-1))
  exact ⟨hh,h.pack_cap hz hb hs hf (by omega)⟩

theorem Peak.pack_box_unit (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hj : a z≤4*(a (z-1)+2)) (hy : 4*Q 2 z≤a (z-1)) :
    q<packBox (2*Q 2 z) := by
  apply h.pack_cap hz hb hs hf
  have hu := Nat.mul_le_mul_left (Q 2 z) hj
  rw [quot,Nat.mul_left_comm,Nat.mul_add] at hu
  have hp := positive (by omega : 0<z-1)
  have hl := Nat.div_mul_le_self (a (2*z)-1) (2*a (z-1))
  change packCeiling z*(2*a (z-1))≤_ at hl
  apply Nat.le_of_not_lt
  intro hh
  have ht := Nat.mul_le_mul_right (2*a (z-1))
    (show 2*Q 2 z+1≤packCeiling z from hh)
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_left_comm (Q 2 z)] at ht
  rw [Nat.mul_comm (Q 2 z) 2] at hu
  omega

end A211384Rounding
#print axioms A211384Rounding.pack_ceiling_price
#print axioms A211384Rounding.Peak.pack_box_pair
#print axioms A211384Rounding.Peak.pack_box_unit
