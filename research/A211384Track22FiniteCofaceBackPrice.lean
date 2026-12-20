import A211384Track22FiniteCofaceBackOdd
import A211384Track22CofaceFourPrice
import A211384Track22OriginEqual
import A211384Track22FiniteLaneHigh

/-!
# The required size of a nearby reset at equal sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.back_pitch (h : Peak p q z) (hz : 120≤z) (hp : 5≤p)
    (he : a (p*z)=modulus (p*z)) (hc : a (z-1)^3<36*a z) :
    a (z-1)^2<3*K p z := by
  have hd := Nat.mul_lt_mul_of_pos_right h.loss (positive (by omega : 0<z-1))
  have ht := Nat.lt_of_le_of_lt (h.back_four hz hp) hd
  have hv := Nat.lt_trans hc (by
    rw [show 36=3*12 by decide,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ht (by decide : 0<3))
  rw [Nat.pow_succ,←Nat.mul_assoc] at hv
  rw [K,←he]
  exact Nat.lt_of_mul_lt_mul_right hv

theorem Peak.back_equal (h : Peak 5 5 z) (hz : 27≤z)
    (hs : (test 5 5 z).oneSided (a (z-1)+2))
    (hf : (test 5 5 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 5 5 z+1)) :
    a (z-1)^2<3*K 5 z ∧ TallJump 5 z := by
  obtain ⟨he,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hc := h.equal_cube hz hs hf hh
  have ht := (h.high_slot (by omega) hs hf hh).1
  rw [←he] at hc
  exact ⟨h.back_pitch (by omega) (by decide) ha hc,(h.tall_either hz hs hf hh).elim id id⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.back_pitch
#print axioms A211384Rounding.Peak.back_equal
