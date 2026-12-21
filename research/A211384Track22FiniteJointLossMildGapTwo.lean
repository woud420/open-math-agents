import A211384Track22FiniteJointLossMildGapPair

/-!
# Two projected rows and the product of their prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild_gap_two (h : Peak 2 q (p*x)) (hz : 27≤p*x)
    (hs : (test 2 q (p*x)).oneSided (a (p*x-1)+2)) (hf : (test 2 q (p*x)).fits (a (p*x-1)+2))
    (hh : a (p*x-1)<2*(slots 2 q (p*x)+1))
    (hd : Q 2 (p*x)*a (p*x-1)<6*Q 2 (p*x-1))
    (o : JointOrbit (p*x) p r s t u v) (hp : 2*p<q) (hr : r<q) (hs' : q≤s)
    (hq : 17≤q) (hr' : 11≤r) (he : 4*q<p*r) : False := by
  have hl := o.hl
  have hi := o.hr
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  obtain ⟨m,hm,hm₁,hm₂,hm₃⟩ := joint_mild_gap_fifth hq (odd_prime_not_even h.pair.right (by omega))
  obtain ⟨k,hk,hk₁,hk₂⟩ := joint_mild_gap_left hl
  obtain ⟨b,hb,hb₀,hb₁,hb₂⟩ := joint_mild_gap_right hr'
  have h₁ := (o.mild11_rungs hx).1
  have h₂ := Nat.mul_div_cancel' h₁.1
  have h₃ : p*x=r*(p*(x/r)) := by rw [Nat.mul_left_comm,h₂]
  have h₄ := o.mild_gap_pair (by omega : k≤p) (by omega : b≤r)
  have h₅ := joint_mild_gap_pad hm₃ hk₂ (rfl : p*x=p*x) h₄ (Nat.le_mul_of_pos_left _ hm)
  have h₆ := joint_mild_gap_pad hm₃ hb₂ h₃ h₄ (Nat.le_mul_of_pos_left _ hm)
  have h₇ := joint_mild_gap_base he hb₁ (by omega) (Nat.le_of_dvd hx h₁.1)
  have h₈ := Nat.le_mul_of_pos_right p (by have := h₁.2;omega : 0<x/r)
  rw [Nat.mul_comm p r] at he
  have h₉ := joint_mild_gap_base he hk₁ (by omega) h₈
  rw [←h₃] at h₉
  have h₁₀ := Nat.le_mul_of_pos_left (p*(x/r)) (by omega : 0<q)
  apply Nat.not_lt_of_ge (h.joint_mild11_pay hz hs hf hh o hp hr hs')
  exact h.joint_mild11_shift hz hs hf hh hd hm hm₁ hm₂ hk hb (.inr hb₀)
    (by omega) (Nat.mul_pos (by omega) hx) h₉ h₇ h₆ h₅

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild_gap_two
