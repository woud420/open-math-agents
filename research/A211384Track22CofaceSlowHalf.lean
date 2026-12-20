import A211384Track22CofaceSlowWeak
import A211384Track22OriginRow

/-!
# A uniform first drop using the previous row for every slot count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_half (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) :
    3*Q p (q*z)<2*Q p (z-1) := by
  have hy := step_base_size (by omega : 26≤z)
  have hq := h.pair.right.large
  have ht := (h.crossing (by omega)).half_step (by omega) hs hf
  have hu := Nat.lt_of_lt_of_le ht (h.row_area hz hs hf)
  have hx : q*(z-1)≤q*z-1 := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hv := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono hx)) hu
  rw [←quot q (z-1),←Nat.mul_assoc _ (Q q (z-1)),Nat.mul_right_comm _ (Q q (z-1)),
    Nat.mul_right_comm _ (Q q (z-1)) (a (z-1)+1)] at hv
  have hh := Nat.lt_of_mul_lt_mul_right hv
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  have hp := Nat.mul_le_mul_left (Q p (z-1)) (by omega : 3*(a (z-1)+1)≤4*a (z-1))
  rw [Nat.mul_left_comm (Q ..),Nat.mul_left_comm (Q ..) 4] at hp
  rw [Nat.mul_assoc 2, Nat.mul_assoc 3]
  rw [Nat.mul_assoc 2] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_half
