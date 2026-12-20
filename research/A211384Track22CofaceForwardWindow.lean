import A211384Track22SpanForward
import A211384Track22CofaceWindow
import A211384Track22OriginSpanLimit

/-!
# A short interval immediately above the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def forwardEnd (p z : Nat) := (p*z-1)/(p-2)+1

theorem forward_end (hp : 5≤p) (hz : 1<z) :
    p*z≤(p-2)*forwardEnd p z ∧ (p-2)*forwardEnd p z<p*z+(p-2) ∧
    z<forwardEnd p z ∧ forwardEnd p z≤2*z ∧ (p-2)*(forwardEnd p z-z)≤2*z+(p-3) := by
  have hv := Nat.mul_pos (by omega : 0<p) (by omega : 0<z)
  have ha : p*z≤(p-2)*forwardEnd p z ∧ (p-2)*forwardEnd p z<p*z+(p-2) := by
    have := Nat.div_add_mod (p*z-1) (p-2)
    have := Nat.mod_lt (p*z-1) (by omega : 0<p-2)
    unfold forwardEnd
    rw [Nat.mul_succ]
    omega
  have he : p*z=(p-2)*z+2*z := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have hl : z<forwardEnd p z := Nat.lt_of_mul_lt_mul_left
    (by omega : (p-2)*z<(p-2)*forwardEnd p z)
  refine ⟨ha.1,ha.2,hl,?_,by rw [Nat.mul_sub];omega⟩
  by_cases h : 2*z<forwardEnd p z
  · have hi := Nat.mul_le_mul_left (p-2) h
    have hj := Nat.mul_le_mul_right z (show 2≤p-2 by omega)
    rw [Nat.mul_succ,Nat.mul_left_comm (p-2) 2] at hi
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.forward_end
