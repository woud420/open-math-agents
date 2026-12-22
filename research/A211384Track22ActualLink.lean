import A211384Track22ActualTop
import A211384Track22ActualMeet

/-!
# A large jump at the intermediate composite
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem binary_big (h : Binary j t) : 25824426653 < modulus t := by
  have hi := h.late
  have hh := (Nat.pow_le_pow_right (by decide : 0 < 200000)
    (show 7 ≤ j-5 by omega)).trans_lt (binary_level h)
  have hu := (show credit*25824426653 ≤ 200000^7 by decide +kernel).trans_lt hh
  exact Nat.lt_of_mul_lt_mul_left hu

theorem binary_term (h : Binary j t) :
    R 2 j^2 < a t := by
  let u := R 2 j
  have hi := h.late
  have ht := h.lo
  have hx : 2048 < t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 11 ≤ j-1 by omega)).trans_lt ht
  have hy := gap hx.le
  rw [show a 2048 = 5857298583837120 from value_11] at hy
  by_cases hu : u ≤ 1000000
  · exact (Nat.pow_le_pow_left hu 2).trans_lt (by omega)
  have hp : credit ≤ u^(j-6) :=
    (show credit ≤ 1000000^6 by decide +kernel).trans
      ((Nat.pow_le_pow_left (show 1000000 ≤ u by omega) 6).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have hh := h.atExit.low t le_rfl h.hi.le
  have ht' : 2^j ≤ 2*t := by
    rw [←Nat.sub_add_cancel (by omega : 1 ≤ j),Nat.pow_succ']
    exact Nat.mul_le_mul_left _ ht.le
  have ha := (term_mono ht').trans ((quot 2 t).symm.le.trans
    (Nat.mul_le_mul_right _ (show Q 2 t ≤ u by exact Nat.le_of_lt_succ hh)))
  have hb := h.slow.trans_le (Nat.mul_le_mul hp ha)
  change u^(j-3) < _ at hb
  rw [show j-3=j-6+3 by omega,Nat.pow_add] at hb
  have hc := Nat.lt_of_mul_lt_mul_left hb
  rw [show 3 = 2+1 by decide,Nat.pow_succ'] at hc
  exact Nat.lt_of_mul_lt_mul_left hc

theorem binary_composite (h : Binary j t) : AtComposite 2 11 t (R 2 j) := by
  have hi := h.late
  have hx : 2048 < t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 11 ≤ j-1 by omega)).trans_lt h.lo
  have ht := h.atExit
  have hl := ht.low t le_rfl h.hi.le
  have ha := crossing_step (by decide : 0 < 2) (by omega : 3 ≤ t) ht.high hl
  have hb := binary_term h
  have hn : R 2 j ≤ R 2 j ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (R_pos (by decide) _)
  have hc : 1 < a t - a (t-1) := by
    by_contra! hg
    have hh := ha.trans (Nat.mul_le_mul_left _ hg)
    rw [Nat.mul_one,show a 2=3 by decide] at hh
    omega
  refine ⟨hx,?_,Nat.le_of_lt_succ hl,ht.high,hc,ha,crossing_limit (by decide) (by omega) ht.high hl⟩
  intro hp
  have := prime_step (prime_iff.mpr hp) (by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.binary_big
#print axioms A211384Rounding.LastFall.binary_term
#print axioms A211384Rounding.LastFall.binary_composite
