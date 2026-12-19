import A211384Track22OffsetKSemi

/-!
# A lower bound for the jump from repeated triplings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem StrictBefore.offset_factor (h : StrictBefore n) (hz : 3≤z) (hk : 1<k) (hm : 0<m)
    (hn : k*m*(3^b*z)<n) : Q (k*m) z+b*Q m z≤Q (k*m) (3^b*z) := by
  have hv := Nat.le_mul_of_pos_left z hm
  have ho : ¬2∣3^b := by
    clear hn
    induction b with
    | zero => decide
    | succ b ih => rw [Nat.pow_succ]; exact odd_mul_three ih
  have hi := Nat.le_mul_of_pos_left (m*(3^b*z)) (by omega : 0<k)
  rw [Nat.mul_assoc k m] at hn
  have hu := h.prior.row hm (Nat.pow_pos (by decide : 0<3) (n:=b)) (by omega : 1<z)
    (.inr ho) (by omega)
  have hw := h.offset_chain (by omega : 3≤m*z) hk
    (by rw [Nat.mul_left_comm (3^b) m];exact hn : k*(3^b*(m*z))<n)
  have ha := Nat.mul_le_mul hw hu
  rw [Nat.add_mul,Nat.mul_left_comm (3^b) m] at ha
  rw [q_mul hm (by omega : 0<z),
    q_mul hm (Nat.mul_pos (Nat.pow_pos (by decide : 0<3)) (by omega : 0<z))]
  exact ha

theorem FirstWeak.offset_factor_cost (h : FirstWeak p q z) (hz : 3≤z) (hk : 1<k)
    (hm : 0<m) (ht : t=k*m*z+1) (hp : 6*(k*m)*t≤p) (hq : 4*(k*m)*((3^b*z)*t)≤q) :
    a (k*m*z)+b*a (m*z)<a t ∧ b*a (m*z)<modulus t := by
  have hi := Nat.le_mul_of_pos_left z (Nat.pow_pos (by decide : 0<3) (n:=b))
  have hi' := Nat.lt_of_lt_of_le hk (Nat.le_mul_of_pos_right _ hm)
  have hv := offset_fits h.base hi' (by omega : 1<3^b*z) ht hp hq
  have hh := h.before.prior.offset_jump h.base hi' (by omega) ht hp hq h.weak
    (h.before.offset_factor hz hk hm hv)
  rw [Nat.mul_assoc b,quot] at hh
  exact hh

end A211384Rounding
#print axioms A211384Rounding.StrictBefore.offset_factor
#print axioms A211384Rounding.FirstWeak.offset_factor_cost
