import A211384Track22OriginEqualExact
import A211384Track22FiniteEqualModulus

/-!
# Nine prime factors from two simultaneous falls
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.fourth_two (h : Peak p q z) (hz : 27≤z)
    (hh : a (z-1)<2*(slots p q z+1))
    (hl : Q p z*a (z-1)<b*Q p (z-1)) (hr : Q q z*a (z-1)<c*Q q (z-1)) :
    a (z-1)^4<3*multiplier (p*q*z)*(b*c)*a z := by
  have hy := step_base_size (by omega : 26≤z)
  have ht := (h.crossing (by omega)).two_falls_exact hl hr
  have hw := (h.crossing (by omega)).fall_bound ht
    (by repeat' first | apply Nat.mul_pos | omega)
  rw [Nat.pow_succ',Nat.pow_succ,Nat.pow_two]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (by omega : a (z-1)≤3*slots p q z))
  rw [Nat.mul_assoc]
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hw (by decide : 0<3)) (by ac_rfl)

theorem Peak.nine_force (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hu : a (z-1)^4<c*a z) (hc : c≤a (Nat.sqrt z)) :
    9≤z.primeFactors.card := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  by_contra! he
  have ht := h.before.delete_modulus h.base hn (h.high_slot (by omega) hs hf hh).2.1
    (by omega : z.primeFactors.card≤2*2+4) (by decide)
  rw [(h.step_resets (by omega) (by omega) hs hf).1,Nat.mul_comm] at hu
  exact Nat.not_le_of_gt hu (le_trans (Nat.mul_le_mul_left _ hc) ht)

theorem Peak.nine_both (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hl : Q p z*a (z-1)<b*Q p (z-1)) (hr : Q q z*a (z-1)<c*Q q (z-1))
    (hm : 3*multiplier (p*q*z)*(b*c)≤a (Nat.sqrt z)) :
    9≤z.primeFactors.card :=
  h.nine_force hz hs hf hh (h.fourth_two hz hh hl hr) hm

theorem Peak.nine_equal (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hm : 108*multiplier (p*p*z)≤a (Nat.sqrt z)) : 9≤z.primeFactors.card :=
  h.nine_force hz hs hf hh (h.equal_fourth hz hs hf hh) hm

end A211384Rounding
#print axioms A211384Rounding.Peak.fourth_two
#print axioms A211384Rounding.Peak.nine_force
#print axioms A211384Rounding.Peak.nine_both
#print axioms A211384Rounding.Peak.nine_equal
