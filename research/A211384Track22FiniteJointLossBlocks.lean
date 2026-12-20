import A211384Track22FiniteJointLossOmit

/-!
# Omitting any odd prime costs its entire prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointBlock (z r : Nat) := if r=2 then 2 else r^z.factorization r

theorem joint_block_power (hr : r∈z.primeFactors) : jointBlock z r∣r^z.factorization r := by
  obtain ⟨ht,hd,hz⟩ := Nat.mem_primeFactors.mp hr
  unfold jointBlock
  split
  · rename_i he
    rw [←he]
    exact dvd_pow_self _ (ht.factorization_pos_of_dvd hz hd).ne'
  exact dvd_refl _

theorem joint_block_spec (hr : r∈z.primeFactors) :
    1<jointBlock z r ∧ r∣jointBlock z r ∧ jointBlock z r∣z := by
  obtain ⟨ht,hd,hz⟩ := Nat.mem_primeFactors.mp hr
  have hs := Nat.dvd_trans (joint_block_power hr)
    ((ht.pow_dvd_iff_le_factorization hz).mpr (le_refl _))
  refine ⟨?_,?_,hs⟩
  · unfold jointBlock
    split
    · decide
    exact Nat.one_lt_pow (ht.factorization_pos_of_dvd hz hd).ne' (prime_iff.mpr ht).large
  unfold jointBlock
  split
  · exact dvd_of_eq ‹r=2›
  exact dvd_pow_self _ (ht.factorization_pos_of_dvd hz hd).ne'

theorem joint_block_corner (hr : r∈z.primeFactors) :
    CornerIndex z (z/jointBlock z r) := by
  have hz := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hr).2.2
  obtain ⟨hl,_,hd⟩ := joint_block_spec hr
  exact ⟨Nat.div_pos (Nat.le_of_dvd hz hd) (Nat.zero_lt_of_lt hl),
    Nat.div_lt_self hz hl,Nat.div_dvd_of_dvd hd⟩

theorem Peak.joint_held (h : Peak p q z) (ht : IsPrime t)
    (he : ¬OriginRise p q z t) (h₁ : IsPrime s) (h₂ : IsPrime u)
    (hn : s*u=p*q) (hi : CornerIndex z i)
    (ha : (a (s*z)).factorization t≤(a (s*i)).factorization t)
    (hm : JointMaximum t (s*z) (s*i)) (hr : r∈(z/i).primeFactors) :
    r∈z.primeFactors ∧ JointSilent t (s*z) r ∧ (r≠2 → ¬r∣s*i) ∧
    jointBlock z r∣z/i ∧ i∣z/jointBlock z r := by
  obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hh : r∈z.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hr',Nat.dvd_trans hd hi.complement.2.1,(Nat.zero_lt_of_lt h.base).ne'⟩
  have hu := h.joint_omit ht he (prime_iff.mpr hr') h₁ h₂ hn hi hd ha
  have hx : jointBlock z r∣z/i := by
    unfold jointBlock
    split
    · rename_i hv
      exact hv ▸ hd
    rename_i hv
    exact joint_full_odd hm (prime_iff.mpr hr') hv hu hi _
      ((hr'.pow_dvd_iff_le_factorization (Nat.zero_lt_of_lt h.base).ne').mpr (le_refl _))
  refine ⟨hh,hu,fun ho=>hm.omit_odd (prime_iff.mpr hr') ho hu,hx,?_⟩
  apply (Nat.dvd_div_iff_mul_dvd (joint_block_spec hh).2.2).mpr
  exact Nat.dvd_trans (Nat.mul_dvd_mul_right hx i) (by rw [Nat.div_mul_cancel hi.2.2])

end A211384Rounding
#print axioms A211384Rounding.joint_block_power
#print axioms A211384Rounding.joint_block_spec
#print axioms A211384Rounding.joint_block_corner
#print axioms A211384Rounding.Peak.joint_held
