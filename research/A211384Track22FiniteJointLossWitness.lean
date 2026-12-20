import A211384Track22FiniteJointLossSlope

/-!
# The same signed exponent excess produces large multipliers on both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointSlope.amount (h : JointSlope p q z k b w d t i j)
    (he : jointLength (z/i)≤k) :
    d.factorization t+(b+w)<(cornerRaw p q z i j).factorization t := by
  have hx := Nat.le_mul_of_pos_left b (by omega : 0<k+1-jointLength (z/i))
  have hy := Nat.le_mul_of_pos_left w (by omega : 0<j.log2+1)
  have hh := h.2.2
  omega

theorem JointSlope.left (h : JointSlope p q z k b w d t i j)
    (hp : IsPrime p) (hq : IsPrime q) (ht : IsPrime t)
    (he : jointLength (z/i)≤k)
    (hm : ∀ u v, u+v< i+j → ¬JointSlope p q z k b w d t u v) :
    t^(b+1)∣multiplier (p*i) := by
  have hi := h.1
  have hj := h.2.1
  have hg := mul_pos_of_step (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1)
  apply ((prime_iff.mp ht).pow_dvd_iff_le_factorization hg.ne').mpr
  apply joint_value_lift (k:=d.factorization t+(k-jointLength (z/i))*b+(j.log2+1)*w)
    hp hq ht (Nat.zero_lt_of_lt hi.2.1) hi hj
  · intro u hu hl hd
    have hx := hi.down hu hl hd
    have hy := (joint_length_step hi hx hd).2 hl
    have hv := Nat.le_of_not_lt fun hz=>hm u j (by omega) ⟨hx,hj,hz⟩
    apply le_trans hv
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right b
      (by omega))) (Nat.le_refl _)
  have hx := h.2.2
  rw [show k+1-jointLength (z/i)=k-jointLength (z/i)+1 by omega,Nat.succ_mul] at hx
  omega

theorem JointSlope.right (h : JointSlope p q z k b w d t i j)
    (hp : IsPrime p) (hq : IsPrime q) (ht : IsPrime t)
    (hm : ∀ u v, u+v< i+j → ¬JointSlope p q z k b w d t u v) :
    t^(w+1)∣multiplier (q*j) := by
  have hi := h.1
  have hj := h.2.1
  have hg := mul_pos_of_step (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hj.1)
  apply ((prime_iff.mp ht).pow_dvd_iff_le_factorization hg.ne').mpr
  apply joint_value_lift (k:=d.factorization t+(k+1-jointLength (z/i))*b+j.log2*w)
    hq hp ht (Nat.zero_lt_of_lt hi.2.1) hj hi
  · intro u hu hl hd
    have hx := hj.down hu hl hd
    have hy := tie_log_drop hu hl hd
    have hv := Nat.le_of_not_lt fun hz=>hm i u (by omega) ⟨hi,hx,hz⟩
    rw [corner_link_swap]
    exact le_trans hv (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right w hy))
  have hx := h.2.2
  rw [Nat.succ_mul] at hx
  rw [corner_link_swap]
  omega

end A211384Rounding
#print axioms A211384Rounding.JointSlope.amount
#print axioms A211384Rounding.JointSlope.left
#print axioms A211384Rounding.JointSlope.right
