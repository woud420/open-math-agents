import A211384Track22OffsetKReset

/-!
# An offset with two distinct prime factors forces an earlier, strictly smaller gcd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_coeff (ht : 3≤t)
    (h : a (t-1)<b*(a t-a (t-1))) : a t≤b*modulus t := by
  rw [recurrence ht] at *
  have hh := step_le ht
  rw [recurrence ht] at hh
  have hl := Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left b
    (by omega : (a (t-1)/modulus t+1)*modulus t-a (t-1)≤modulus t))
  have hv := (Nat.div_lt_iff_lt_mul (modulus_pos t)).mpr hl
  exact Nat.mul_le_mul_right _ hv

theorem FirstWeak.offset_coeff (h : FirstWeak p q z) (hz : 3≤z)
    (hk : 1<k) (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*((u*z)*t)≤q)
    (hu : 1<u) (ho : ¬2∣k ∨ ¬2∣u) :
    a t≤G k u z*modulus t := by
  have hb := Nat.lt_trans h.base (lt_index hk (by omega))
  apply A211384Rounding.offset_coeff (by omega)
  rw [show t-1=k*z by omega]
  exact (h.offset_common_cost hz hk ht hp hq hu ho).1

theorem offset_cover_pair (hr : IsPrime r) (hs : IsPrime s)
    (hc : cover r s (s*x)) :
    modulus (r*(s*x))∣L r s x := by
  apply (part_spec _ _ _).mpr
  intro i _ hl hd
  rcases covered_divisors hr (by have := hs.large;omega) hc hl hd with hh|hh
  · exact Nat.dvd_trans (divides hh) (Nat.dvd_lcm_right ..)
  exact Nat.dvd_trans (divides hh) (Nat.dvd_lcm_left ..)

theorem StrictBefore.offset_smaller (h : StrictBefore n) (hr : IsPrime r) (hs : IsPrime s)
    (hl : r<s) (hx : 1<x) (ht : t=r*(s*x)) (hn : t<n) (hh : 12<t)
    (he : ¬ThreeDistinct t) (hv : a t≤b*modulus t) : G r s x<b := by
  subst t
  have hr' := hr.large
  have hs' := hs.large
  have hl' := all_or_extra hr hs (by omega) he
  have ha := Nat.le_of_dvd (pair_pos (by omega : 0<r) (by omega : 0<s)
    (by omega : 0<x)) (offset_cover_pair hr hs hl')
  have hi := h r s x ⟨hr,hs,by omega⟩ hx (by rwa [Nat.mul_assoc]) (by rwa [Nat.mul_assoc])
  have hu := Nat.mul_lt_mul_of_pos_right hi
    (positive (Nat.mul_pos (by omega : 0<s) (by omega : 0<x)))
  rw [quot,←quot s x,←Nat.mul_assoc,←pair_eq] at hu
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hu
    (Nat.le_trans hv (Nat.mul_le_mul_left _ ha)))

end A211384Rounding
#print axioms A211384Rounding.offset_coeff
#print axioms A211384Rounding.FirstWeak.offset_coeff
#print axioms A211384Rounding.offset_cover_pair
#print axioms A211384Rounding.StrictBefore.offset_smaller
