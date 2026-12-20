import A211384Track22FiniteJointLossRange

/-!
# Every prime absent from smaller losses is fully supported after deleting two distinct blocks
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_complement_exists (hi : CornerIndex z i) :
    ∃ r, r∈(z/i).primeFactors := by
  have hl := hi.complement.1
  obtain ⟨r,hr,hv⟩ := Nat.exists_prime_and_dvd (by omega : z/i≠1)
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hv,by omega⟩⟩

theorem Peak.joint_block_pair (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (ht : IsPrime t) (hd : t∣requirement p q z)
    (he : ¬OriginRise p q z t) :
    p≠q ∧ ∃ r s,r∈z.primeFactors ∧ s∈z.primeFactors ∧ r≠s ∧ r≠p ∧ s≠q ∧
      JointSilent t (p*z) r ∧ JointSilent t (q*z) s ∧
      t^((requirement p q z).factorization t)∣jointBlockCell p q z r s := by
  obtain ⟨hne,i,j,hi,hj,hl,h₁,h₂,h₃,h₄,h₅⟩ :=
    (h.joint_origin_forced hz hs hf ht hd).resolve_left he
  obtain ⟨r,hr⟩ := joint_complement_exists hi
  obtain ⟨s,hs⟩ := joint_complement_exists hj
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨hr',hr₀,_,_,hi'⟩ := h.joint_held ht he hp hq rfl hi h₃.ge h₁ hr
  obtain ⟨hs',hs₀,_,_,hj'⟩ := h.joint_held ht he hq hp (Nat.mul_comm ..) hj h₄.ge h₂ hs
  have hu := corner_raw_need hp' hq' hz' hi hj
  have hv := Nat.pos_of_dvd_of_pos hu (requirement_pos hp' hq' hz')
  have hw := ((prime_iff.mp ht).pow_dvd_iff_le_factorization hv.ne').mpr h₅.ge
  have hx := Nat.dvd_trans hw (joint_block_cell_raw hp' hq' hr' hs' hi hj hi' hj')
  refine ⟨hne,r,s,hr',hs',?_,?_,?_,hr₀,hs₀,hx⟩
  · have hcp := (hi.sep hj hl).2.2
    rintro rfl
    have hg := Nat.dvd_gcd (Nat.mem_primeFactors.mp hr).2.1 (Nat.mem_primeFactors.mp hs).2.1
    rw [hcp.gcd_eq_one] at hg
    exact (Nat.mem_primeFactors.mp hr).1.ne_one (Nat.eq_one_of_dvd_one hg)
  · intro eh
    have hy : p∣z/i := eh ▸ (Nat.mem_primeFactors.mp hr).2.1
    have hi' : p*i∣z := Nat.dvd_trans (Nat.mul_dvd_mul_right hy _) (by rw [hi.complement.2.2])
    have hi₀ := joint_value_dvd (positive (Nat.mul_pos hp' hi.1))
      (positive hz') (divides hi') t
    have hh := (prime_iff.mp ht).factorization_pos_of_dvd (requirement_pos hp' hq' hz').ne' hd
    rw [←joint_base_top hp hq hz',joint_value_residual
      (positive (Nat.mul_pos hp' hz')) (joint_base_pos hp.large hq' hz'),jointFoot,
      joint_value_mul (pitch_pos hp.large (Nat.mul_pos hq' hz')) (positive hz')] at hh
    omega
  · intro eh
    have hy : q∣z/j := eh ▸ (Nat.mem_primeFactors.mp hs).2.1
    have hj' : q*j∣z := Nat.dvd_trans (Nat.mul_dvd_mul_right hy _) (by rw [hj.complement.2.2])
    have hj₀ := joint_value_dvd (positive (Nat.mul_pos hq' hj.1))
      (positive hz') (divides hj') t
    have hh := (prime_iff.mp ht).factorization_pos_of_dvd (requirement_pos hp' hq' hz').ne' hd
    rw [need_symm p q,←joint_base_top hq hp hz',joint_value_residual
      (positive (Nat.mul_pos hq' hz')) (joint_base_pos hq.large hp' hz'),jointFoot,
      joint_value_mul (pitch_pos hq.large (Nat.mul_pos hp' hz')) (positive hz')] at hh
    omega

end A211384Rounding
#print axioms A211384Rounding.joint_complement_exists
#print axioms A211384Rounding.Peak.joint_block_pair
