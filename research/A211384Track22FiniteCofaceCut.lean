import A211384Track22FiniteCofacePitch
import A211384Track22StepJump

/-!
# A single earlier quotient bounds both the multiplier and the slot count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem coface_price (hp : 1<p) (hq : 1<q) (hz : 0<z) :
    slots p q z*K q (p*z)<Q q z ∧ Q q z≤(slots p q z+1)*K q (p*z) := by
  have hg := Nat.zero_lt_of_lt hp
  have he := corner_num_cross hq hg hz
  obtain ⟨h₁,h₂⟩ := corner_num_slots hq hp hz
  have hd := corner_num_pos (p:=q) (q:=p) hz
  have hk := pitch_pos hq (Nat.mul_pos hg hz)
  rw [slots_swap] at h₁ h₂
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=cornerNum q p z)
    rw [he,←Nat.mul_assoc,Nat.mul_comm (cornerNum ..)]
    exact Nat.mul_lt_mul_of_pos_right h₁ hk
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [he,←Nat.mul_assoc (cornerNum ..),Nat.mul_comm (cornerNum ..)]
  exact Nat.mul_le_mul_right _ h₂

theorem Peak.coface_cut (h : Peak p q z) (hi : CornerIndex z i) :
    slots p q z*cofaceAsk p q z i<Q q z ∧
    multiplier (p*q*z)*cofaceAsk p q z i<Q q z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hi' := coface_ask_lower (by omega : 0<p) hq hz hi.1 hi.2.1 hi.2.2
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hi') (coface_price hp hq hz).1,?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hi')
  rw [Nat.mul_comm p q,←corner_num_greedy hq (by omega) hz]
  exact h.symm.loss

theorem Peak.coface_limit (h : Peak p q z)
    (hh : a (z-1)<2*(slots p q z+1)) (hi : CornerIndex z i) :
    (a (z-1)-1)*cofaceAsk p q z i<2*Q q z := by
  have ht := Nat.mul_le_mul_right (cofaceAsk p q z i)
    (show a (z-1)-1≤2*slots p q z by omega)
  rw [Nat.mul_assoc] at ht
  have := (h.coface_cut hi).1
  omega

end A211384Rounding
#print axioms A211384Rounding.coface_price
#print axioms A211384Rounding.Peak.coface_cut
#print axioms A211384Rounding.Peak.coface_limit
