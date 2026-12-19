import A211384Track22JointTailRange

/-!
# Explicit exclusions when the primes of the base are small compared to the other factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.tail_wide_three (h : Peak 2 q (3*w)) (ho : ¬2∣3*w) (hb : Q 2 (3*w)≤b)
    (hz : JointSparse (3*w)) (hs : 20≤q) (ha : WideTail 3 q w)
    (hm : a (q*(3*w))≤b*modulus (q*(3*w))) : Q 3 q≤b^11 := by
  have hw : 0<w := by omega
  have hb' := h.tail_base hb
  have hq := h.pair.right
  have he := h.before
  rw [Nat.mul_assoc 2 q,Nat.mul_left_comm q 3] at he
  have hc := h.joint_all ho hb
  rw [Nat.mul_left_comm q 3] at hc
  have hv := offset_not_even (odd_prime_not_even hq (by omega)) ho
  rw [Nat.mul_left_comm q 3] at hv
  have hl := Nat.le_mul_of_pos_right q hw
  by_cases hi : w<5
  · by_cases hj : 6*w≤q
    · exact h.tail_limit_three ho hb hz hj hm
    rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 by omega) with he|he|he|he <;> omega
  rw [Nat.mul_left_comm q 3] at hm
  by_cases hk : Q 3 q<b^9
  · exact Nat.le_trans (Nat.le_of_lt hk) (Nat.pow_le_pow_right (by omega) (by decide))
  have hf := he.tail_any (by omega) threePrime hq (by omega) (by decide)
    hw (Nat.pow_pos (by omega : 0<b)) (he.tail_three (by omega) hv hz hc)
    (he.tail_three_step (by omega) hv hz hc)
    (by rw [←Nat.pow_mul];exact Nat.le_of_not_lt hk)
    (he.tail_top_three hq hs hv (by omega) hc ha) hm
  rw [←Nat.pow_mul,←Nat.pow_two,←Nat.pow_add] at hf
  exact hf

theorem Peak.tail_wide_five (h : Peak 2 q (5*w)) (ho : ¬2∣5*w) (ht : ¬3∣q*w)
    (hb : Q 2 (5*w)≤b) (hz : JointSparse (5*w)) (hd : 1<d) (hh : 8*d≤q) (hs : 20≤q)
    (ha : WideTail 5 q w) (hm : a (q*(5*w))≤b*modulus (q*(5*w))) : Q 2 d≤b^11 := by
  apply Nat.le_of_not_lt
  intro hg
  have hw : 0<w := by omega
  have hl := Nat.le_mul_of_pos_right q hw
  have hb' := h.tail_base hb
  have hq := h.pair.right
  have he := h.before
  rw [Nat.mul_assoc 2 q,Nat.mul_left_comm q 5] at he
  have hc := h.joint_all ho hb
  rw [Nat.mul_left_comm q 5] at hc hm
  have hv := he.tail_five_step hs ho ht hc
  have hi : TailLinks 5 q w (b^3) := by
    intro x y hx hy hxy
    rcases hy with hy|hy
    · have hu := he.tail_wide_ratio hq ho ht hc hz hd hh hs hb' ha hg hx hy hxy
      have hu' := Nat.mul_lt_mul_of_pos_left hu (by omega : 0<q)
      rw [Nat.mul_left_comm q 10] at hu'
      have hn := Nat.mul_lt_mul_of_pos_left (hy.lt hw) (by omega : 0<q)
      have hy' := Nat.le_mul_of_pos_right q (Nat.pos_of_dvd_of_pos hx.dvd hw)
      exact he.five_transfer (by omega) (by omega) (by omega)
        (hc _ (by omega) (Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left q hx.dvd) 5))
        (hc _ (by omega) (Nat.mul_dvd_mul_left 5 (Nat.mul_dvd_mul_left q hy.dvd)))
        (fits_big (by omega) (by omega))
    obtain ⟨r,hr,hn,hrw⟩ := hx
    rw [hy,hrw]
    exact hv _ _ hr hn (by rw [←hrw];exact Nat.dvd_refl _)
  have hg' := Nat.lt_of_lt_of_le hg
    (he.tail_witness (by decide : 3≤5) (by omega : 0<q) (by omega) hd (by omega))
  by_cases hl' : w<8
  · have hk := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 6≤11))
      (Nat.le_of_lt hg')
    rw [show 6=3+3 by decide,Nat.pow_add] at hk
    have hj := he.tail_uniform (by omega) fivePrime hq (by omega) (by decide) hw
      (Nat.pow_pos (by omega)) hi hv hk hm
    have := tail_small hb' (bounded_transfer hw (by omega)) hj
    exact Nat.not_le_of_lt hg' (Nat.le_trans this (Nat.pow_le_pow_right (by omega) (by decide)))
  have hh' := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 9≤11))
    (Nat.le_of_lt hg')
  have hj := he.tail_any (by omega) fivePrime hq (by omega) (by decide) hw
    (Nat.pow_pos (by omega)) hi hv (by rw [←Nat.pow_mul];exact hh')
    (he.tail_top_five hq hs ht (by omega) hc ha) hm
  rw [←Nat.pow_mul,←Nat.pow_two,←Nat.pow_add] at hj
  exact Nat.not_le_of_lt hg' hj

end A211384Rounding
#print axioms A211384Rounding.Peak.tail_wide_three
#print axioms A211384Rounding.Peak.tail_wide_five
