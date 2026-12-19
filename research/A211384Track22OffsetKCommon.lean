import A211384Track22OffsetKOdd

/-!
# The jump is controlled by every earlier common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Strictness forces the next quotient to gain at least a full
multiple of the earlier quotient divided by the common divisor. -/
theorem StrictBefore.offset_common (h : StrictBefore n)
    (hk : 1<k) (hu : 1<u) (hz : 3≤z) (ho : ¬2∣k ∨ ¬2∣u)
    (hn : k*(u*z)<n) :
    Q k z+residual (Q k z) (Q u z)≤Q k (u*z) := by
  have ha : 6≤k*u := by
    rcases ho with hr|hr
    · exact Nat.mul_le_mul (by omega : 3≤k) (by omega : 2≤u)
    exact Nat.mul_le_mul (by omega : 2≤k) (by omega : 3≤u)
  have ht : 12<k*(u*z) := by
    rw [←Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (by decide : 12<6*3) (Nat.mul_le_mul ha hz)
  have hh := h.offset_row hk hu (by omega) ho ht hn
  have hd := Nat.dvd_trans (residual_into_pitch hk hu (by omega : 0<z))
    (pitch_dvd hk (by have := lt_index hu (by omega : 0<z);omega))
  have := Nat.le_of_dvd (by omega : 0<Q k (u*z)-Q k z)
    (Nat.dvd_sub hd (residual_dvd ..))
  omega

theorem offset_common_cost (hz : 3≤z) (hk : 1<k) (ht : t=k*z+1)
    (hv : Q k z+residual (Q k z) (Q u z)≤Q k d) (hh : Q k d*a z<a t) :
    a (k*z)<G k u z*(a t-a (k*z)) ∧ a (k*z)<G k u z*modulus t := by
  have ha := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hv) hh
  rw [Nat.add_mul,quot] at ha
  have hg : 0<G k u z := Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega))
  have hi := Nat.mul_lt_mul_of_pos_left
    (by omega : residual (Q k z) (Q u z)*a z<a t-a (k*z)) hg
  rw [←Nat.mul_assoc,G,Nat.mul_comm _ (residual ..),residual_mul,quot] at hi
  have hb := Nat.lt_trans (by omega : 1<z) (lt_index hk (by omega))
  have hm := step_le (by omega : 3≤t)
  rw [show t-1=k*z by omega] at hm
  exact ⟨hi,Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ (by omega))⟩

theorem FirstWeak.offset_common_cost (h : FirstWeak p q z) (hz : 3≤z)
    (hk : 1<k) (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*((u*z)*t)≤q)
    (hu : 1<u) (ho : ¬2∣k ∨ ¬2∣u) :
    a (k*z)<G k u z*(a t-a (k*z)) ∧ a (k*z)<G k u z*modulus t := by
  have hi := Nat.lt_trans h.base (lt_index hu (by omega : 0<z))
  have hn := offset_fits h.base hk hi ht hp hq
  exact A211384Rounding.offset_common_cost hz hk ht (h.before.offset_common hk hu hz ho hn)
    (h.before.prior.offset_upper h.base hk hi ht hp hq h.weak)

end A211384Rounding
#print axioms A211384Rounding.StrictBefore.offset_common
#print axioms A211384Rounding.offset_common_cost
#print axioms A211384Rounding.FirstWeak.offset_common_cost
