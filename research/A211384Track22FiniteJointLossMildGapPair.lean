import A211384Track22FiniteJointLossMildGapArithmetic

/-!
# Bounds on the two integer shifts
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild_gap_base (he : 4*q<p*r)
    (hb : r≤4*b) (hb' : b≤r) (hr' : r≤x) :
    q*x≤b*(p*x-1) := by
  have h₁ := Nat.mul_le_mul_left p hb
  rw [Nat.mul_left_comm p] at h₁
  have h₂ := Nat.mul_le_mul_right x (show q+1≤p*b by omega)
  rw [Nat.succ_mul,Nat.mul_comm p b,Nat.mul_assoc] at h₂
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem JointOrbit.mild_gap_pair (o : JointOrbit z p r s t u v)
    (hk : k≤p) (hb : b≤r) : 35*(k*b+1)≤z := by
  have hp := o.hl
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  obtain ⟨x,hx,hz⟩ := o.decomp
  have h₂ := Nat.le_mul_of_pos_right v hx
  have h₃ := Nat.le_mul_of_pos_left (v*x) (by omega : 0<u)
  have h₄ := Nat.le_mul_of_pos_left (u*(v*x)) (by omega : 0<t)
  have h₅ := Nat.mul_le_mul (by omega : 7≤s) (by omega : 10≤t*(u*(v*x)))
  have h₆ := Nat.mul_le_mul (le_refl (p*r)) h₅
  rw [Nat.mul_assoc p r _, Nat.mul_assoc p r _, ←hz,Nat.mul_comm r 70,Nat.mul_left_comm p 70] at h₆
  have h₇ := Nat.mul_le_mul hk hb
  have h₈ := Nat.mul_pos (by omega : 0<p) (by omega : 0<r)
  omega

end A211384Rounding
#print axioms A211384Rounding.JointOrbit.mild_gap_pair
