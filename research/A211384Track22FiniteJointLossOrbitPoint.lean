import A211384Track22FiniteJointLossOrbitPay
import A211384Track22FiniteSpanArchPeak

/-!
# Comparing two divisors on the opposite side of a binary peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointOrbitPoint (z r : Nat) := r∣z ∧ 1<r ∧ ¬2∣r
def jointOrbitTerm (q z r : Nat) := a (q*(z/r))
def JointOrbitRise (q r s : Nat) := 3*(q*s+r*s)≤2*(q*r)

theorem JointOrbitPoint.pos (hr : JointOrbitPoint z r) : 0<r :=
  Nat.zero_lt_of_lt hr.2.1

theorem JointOrbitPoint.ind (hr : JointOrbitPoint z r) : z=r*(z/r) :=
  (Nat.mul_div_cancel' hr.1).symm

theorem JointOrbitPoint.term (hr : JointOrbitPoint z r) (h : Peak 2 q z) :
    0<jointOrbitTerm q z r := by
  have hz := h.base
  have hq := h.pair.right.large
  exact positive (Nat.mul_pos (by omega)
    (Nat.div_pos (Nat.le_of_dvd (by omega) hr.1) hr.pos))

theorem Peak.joint_orbit_point (h : Peak 2 q z) (hr : JointOrbitPoint z r) :
    2*(q*(z/r))<2*q*z ∧ a (2*(q*(z/r)))≤Q 2 z*jointOrbitTerm q z r := by
  obtain ⟨ha,hb⟩ := h.joint_low hr.2.1 hr.2.2 hr.ind
  exact ⟨ha,by rw [←quot]; exact Nat.mul_le_mul_right _ hb⟩

theorem Peak.joint_orbit_bridge (h : Peak 2 q z)
    (hr : JointOrbitPoint z r) (hs : JointOrbitPoint z s) (hh : s≤2*r) :
    jointOrbitTerm q z r≤Q 2 z*jointOrbitTerm q z s := by
  apply le_trans _ (h.joint_orbit_point hs).2
  unfold jointOrbitTerm
  apply term_mono
  rw [Nat.mul_left_comm 2 q]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hr.pos hs.pos)
  calc
   _ = s*z := by rw [show (z/r)*(r*s)=s*(r*(z/r)) by ac_rfl,←hr.ind]
   _ ≤ (2*r)*z := Nat.mul_le_mul_right _ hh
   _ = _ := by rw [show 2*(z/s)*(r*s)=(2*r)*(s*(z/s)) by ac_rfl,←hs.ind]

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_orbit_point
#print axioms A211384Rounding.Peak.joint_orbit_bridge
