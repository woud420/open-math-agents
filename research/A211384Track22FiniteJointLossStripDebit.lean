import A211384Track22FiniteJointLossStripActive

/-!
# The individual contributions of prime deletions after removing the first two rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointDebit (x r : Nat) := residual (a (15*x/r)) (L 3 5 x)

theorem joint_debit_eq (hr : r∈rungBand (5*x) 5) :
    15*x/r=3*(5*x/r) ∧ 0<15*x/r := by
  have h₁ := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1)
  have hv := Nat.mul_div_cancel' h₁.2.1
  have hi := Nat.mul_pos (by decide : 0<3) (tie_mass_div (Finset.mem_filter.mp hr).1).1
  have h₂ : 15*x=r*(3*(5*x/r)) := by rw [Nat.mul_left_comm r 3,hv];omega
  rw [h₂,Nat.mul_div_cancel_left _ h₁.1.pos]
  exact ⟨rfl,hi⟩

theorem joint_debit_pos (hr : r∈rungBand (5*x) 5) :
    0<jointDebit x r :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (joint_debit_eq hr).2)

theorem joint_debit_dvd (hr : r∈rungBand (5*x) 5) :
    jointDebit x r ∣ jointCharges x r := by
  apply (residual_spec (positive (joint_debit_eq hr).2)).mpr
  have hd := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).2.1
  rw [(joint_debit_eq hr).1,←quot]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (divides (Nat.div_dvd_of_dvd hd))
    (Nat.dvd_lcm_right ..))



theorem joint_debit_cover (hx : 0<x) (ho : ¬2∣15*x) :
    C 3 5 x∣(rungBand (5*x) 5).lcm (jointDebit x) := by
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
  have h₂ : 15*x/r=y := by rw [show 15*x=r*y from hu,Nat.mul_div_cancel_left _ (by omega)]
  rw [←h₂]
  exact (residual_spec (positive (joint_debit_eq h₁).2)).mp
    (Finset.dvd_lcm (f:=jointDebit x) h₁)

end A211384Rounding
#print axioms A211384Rounding.joint_debit_eq
#print axioms A211384Rounding.joint_debit_pos
#print axioms A211384Rounding.joint_debit_dvd
#print axioms A211384Rounding.joint_debit_cover
