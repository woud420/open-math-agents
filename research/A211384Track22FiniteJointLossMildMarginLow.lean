import A211384Track22FiniteJointLossMildMarginCube

/-!
# The large deletions contribute a small part of the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointMargin (z : Nat) := a (7*z/17)

theorem Peak.joint_margin_low (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) :
    32768*jointMargin z≤a (z-1) ∧
    131072*Q 2 z^2*jointMargin z≤a (z-1)^3 ∧
    2147483648*Q 2 z*jointMargin z^2≤a (z-1)^3 := by
  have hx := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hx
  have hm := h.joint_margin_paid hz hs hf hh ho hc h₅ (Nat.mul_div_le _ 17) (by omega)
  rw [←quot] at hm
  have hp := positive (by clear * - hz;omega : 0<z-1)
  have hk := le_trans (slot_gcd h).1 (slot_gcd h).2
  exact joint_margin_blocks hp (by clear * - hk hh;omega) (joint_margin_cube hp hx hm)

theorem Peak.joint_margin_half (h : Peak 2 q z) (hz : 27≤z)
    (he : z.primeFactors={5,7,11,13,17,19})
    (hu : q≤47) (ht : d<q*(z/5)) : a (d/2)≤Q 2 z^3*a (z-1) := by
  obtain ⟨hp,hr,_,hs,hv⟩ := joint_bridge_orbit he
  have h₃₅ : JointOrbitPoint z 35 := ⟨(by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd
    hp.1 hr.1,by decide,by decide⟩
  have h₆₅ : JointOrbitPoint z 65 := ⟨(by decide : Nat.Coprime 5 13).mul_dvd_of_dvd_of_dvd
    hp.1 hs.1,by decide,by decide⟩
  have hi : d/2≤2*(q*(z/19)) := by
    have hi : z/5≤4*(z/19) := by linarith only [hp.ind,hv.ind]
    have hj := Nat.mul_le_mul_left q hi
    rw [Nat.mul_left_comm q 4] at hj
    clear * - ht hj
    omega
  have hj : q*(z/65)≤z-1 := by
    have h := Nat.mul_le_mul_right (z/65) hu
    have hv := h₆₅.ind
    clear * - hz h hv;omega
  have h₀ := h.joint_orbit_bridge h₃₅ h₆₅ (by decide)
  have h₁ := h.joint_orbit_bridge hv h₃₅ (by decide)
  exact le_trans (term_mono hi) (le_trans (h.joint_orbit_point hv).2
    (le_trans (Nat.mul_le_mul_left _ (le_trans h₁ (Nat.mul_le_mul_left _
      (le_trans h₀ (Nat.mul_le_mul_left _ (term_mono hj)))))) (le_of_eq (by ring))))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_margin_low
#print axioms A211384Rounding.Peak.joint_margin_half
