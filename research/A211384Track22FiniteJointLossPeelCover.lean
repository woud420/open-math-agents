import A211384Track22FiniteJointLossPeelPay
import A211384Track22FiniteRungBand

/-!
# Exact denominator left after the two smallest prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_peel_card (hx : 0<x) (hc : (15*x).primeFactors.card≤8) :
    (rungBand (5*x) 5).card≤6 := by
  have hi : 3∈(15*x).primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,by omega,by omega⟩
  have hj : 5∈((15*x).primeFactors.erase 3) :=
    Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,by omega,by omega⟩⟩
  have hu : rungBand (5*x) 5 ⊆ ((15*x).primeFactors.erase 3).erase 5 := by
    intro r hr
    obtain ⟨hr,h₁⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,
      Nat.primeFactors_mono (show 5*x∣15*x from ⟨3,by omega⟩) (by omega) hr⟩⟩
  have hv := Finset.card_le_card hu
  rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi] at hv
  omega

theorem joint_peel_floor (x : Nat) : JointFloor x 7 (rungBand (5*x) 5) := by
  intro r hr
  obtain ⟨hr,h₁⟩ := Finset.mem_filter.mp hr
  have := odd_prime_not_even (prime_iff.mpr (Nat.mem_primeFactors.mp hr).1) (by omega)
  exact ⟨hr,by omega⟩

theorem joint_peel_cover (hx : 0<x) (ho : ¬2∣15*x) (hm : a (15*x)=modulus (15*x)) :
    a (15*x)*a x ≤ a (5*x)*a (3*x)*(∏ r∈rungBand (5*x) 5,jointCharges x r) := by
  have hh : Q 3 (5*x)∣Q 3 x*rungLoss (5*x) 3 5 := by
    apply rung_band_cover threePrime (by omega) (by rwa [show 3*(5*x)=15*x by omega])
    intro s hs hl hn
    have hi := (Nat.mem_primeFactors.mp hs).1.two_le
    have hv : s≠2 := by
      rintro rfl
      have := (Nat.mem_primeFactors.mp hs).2.1
      omega
    have := odd_prime_not_even (prime_iff.mpr (Nat.mem_primeFactors.mp hs).1) (by omega)
    rw [show s=5 by omega,Nat.mul_div_cancel_left x (by decide : 0<5),←quot 3 x]
    exact Nat.mul_dvd_mul_left _ (divides (Nat.dvd_mul_left ..))
  have hu := Nat.le_of_dvd (Nat.mul_pos (q_pos (by decide) hx)
    (rung_band_positive (by decide))) hh
  have hv := Nat.mul_le_mul_right (a x) (Nat.mul_le_mul_right (a (5*x)) hu)
  rw [quot,show 3*(5*x)=15*x by omega,
    show Q 3 x*rungLoss (5*x) 3 5*a (5*x)*a x=
      a (5*x)*(Q 3 x*a x)*rungLoss (5*x) 3 5 by ac_rfl,quot] at hv
  exact hv

end A211384Rounding
#print axioms A211384Rounding.joint_peel_card
#print axioms A211384Rounding.joint_peel_floor
#print axioms A211384Rounding.joint_peel_cover
