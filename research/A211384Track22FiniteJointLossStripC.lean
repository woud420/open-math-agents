import A211384Track22FiniteJointLossStripPay
import A211384Track22CofaceSupport

/-!
# Removing the terms at the two smallest prime divisors leaves an LCM of the other ternary quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_strip_cover (hx : 0<x) (ho : ¬2∣15*x) :
    C 3 5 x∣(rungBand (5*x) 5).lcm (jointCharges x) := by
  apply Nat.dvd_of_mul_dvd_mul_right (pair_pos (by decide : 0<3) (by decide : 0<5) hx)
  rw [face_pair_mul (by decide) (by decide) hx,show 3*(5*x)=15*x by omega]
  have hi : a (5*x)∣L 3 5 x := Nat.dvd_lcm_right ..
  have hj : a (3*x)∣L 3 5 x := Nat.dvd_lcm_left ..
  apply (part_spec ..).mpr
  intro i _ hl hj'
  obtain ⟨r,y,hr,hu,hv⟩ := prime_deletion hl hj'
  have hm := hr.large
  have hf : r≠2 := by rintro rfl;omega
  have hw := odd_prime_not_even hr (by omega)
  apply Nat.dvd_trans (divides hv)
  by_cases hg : r=3
  · subst r
    rw [show y=5*x by omega]
    exact Nat.dvd_mul_left_of_dvd hi _
  by_cases hk : r=5
  · subst r
    rw [show y=3*x by omega]
    exact Nat.dvd_mul_left_of_dvd hj _
  have hd : r∣5*x := (hr.coprime_of_not_dvd
    (fun hd=>hg ((threePrime.factors _ hd).resolve_left (by omega)))).dvd_of_dvd_mul_left
    (show r∣3*(5*x) from ⟨y,by omega⟩)
  have h₁ : r∈rungBand (5*x) 5 := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,hd,by omega⟩,by omega⟩
  have h₂ : y=3*(5*x/r) := Nat.mul_left_cancel (by omega : 0<r)
    (by rw [Nat.mul_left_comm r 3,Nat.mul_div_cancel' hd];omega)
  rw [h₂,←quot]
  exact Nat.mul_dvd_mul (Finset.dvd_lcm (f:=jointCharges x) h₁)
    (Nat.dvd_trans (divides (Nat.div_dvd_of_dvd hd)) hi)

theorem joint_strip_support (hx : 0<x) (ho : ¬2∣15*x)
    (hb : 0<d) (ht : (residual (C 3 5 x) d).primeFactors.card≤6) :
    ∃ e, JointFloor x 7 e ∧ e.card≤6 ∧
      C 3 5 x∣d*(∏ r∈e,jointCharges x r) := by
  have hc : 0<C 3 5 x := Nat.pos_of_mul_pos_right (show
      0<C 3 5 x*L 3 5 x by rw [face_pair_mul (by decide) (by decide) hx];exact modulus_pos _)
  have hf : 0<residual (C 3 5 x) d := Nat.pos_of_dvd_of_pos (residual_dvd ..) hc
  obtain ⟨e,he,hl,hg⟩ := return_support_finset hf
    (l:=rungBand (5*x) 5) (f:=jointCharges x)
    (fun _ hr=>q_pos (by decide) (tie_mass_div (Finset.mem_filter.mp hr).1).1)
    (Nat.dvd_trans (residual_dvd ..) (joint_strip_cover hx ho))
  refine ⟨e,fun _ hr=>joint_peel_floor x _ (he hr),le_trans hl ht,?_⟩
  have := hb
  rw [Nat.mul_comm d]
  exact (residual_spec hc).mp hg

end A211384Rounding
#print axioms A211384Rounding.joint_strip_cover
#print axioms A211384Rounding.joint_strip_support
