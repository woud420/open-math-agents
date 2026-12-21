import A211384Track22FiniteJointLossMild5Descent

/-!
# Six primes above the ternary and quinary cutoffs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxRecDepth 5000 in
theorem Peak.joint_mild7_plain (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 7≤q)
    (hc : z.primeFactors.card=6) (he : ∀ r∈z.primeFactors,q≤r) : False := by
  obtain ⟨hm,_,ha⟩ := h.step_resets (by omega) (by omega) hs hf
  have hv := slot_gcd h
  have hl : a (z-1)≤2*Q 2 z := by omega
  have ht := h.span_rise_endpoint hz hs hf hh hd (k:=1) (by omega)
  have hu := Nat.pow_le_pow_left (Nat.mul_le_mul_right (a (z-1)) hl) 2
  rw [←Nat.pow_two,←Nat.pow_mul,Nat.mul_assoc,Nat.mul_pow 2] at hu
  have hh' := (h.high_slot (by omega) hs hf hh).1
  have hr := h.modulus_square_high hz hs hf hh
  rw [←hm] at hr
  have hw : a (q*z)*a (Nat.sqrt z)≤a (z-1)^6 := by
    apply le_trans _ (show (∏ _i∈z.primeFactors,a (z-1))≤a (z-1)^6 by rw [Finset.prod_const,hc])
    have hk := (Finset.prod_pos (s:=z.primeFactors.erase q)
      (f:=fun r=>Q q (z/r)) (fun r hr=>q_pos (by omega) (joint_hept_pos (Finset.mem_erase.mp hr).2)))
    have hj : Q q z≤∏ r∈z.primeFactors.erase q,Q q (z/r) := by
      apply Nat.le_of_dvd hk
      rw [reset_quotient ha]
      by_contra ho
      obtain ⟨r,y,hr,hn,hy,hb⟩ := factor_missing h.pair.right (by omega : 0<z) ho
      have hf := Finset.mem_erase.mpr ⟨hn,Nat.mem_primeFactors.mpr
        ⟨prime_iff.mp hr,⟨y,hy⟩,by omega⟩⟩
      have hd := Finset.dvd_prod_of_mem (fun r=>Q q (z/r)) hf
      rw [show z/r=y by rw [hy,Nat.mul_div_cancel_left _ (by have := hr.large;omega)]] at hd
      exact hb (dvd_trans (residual_dvd ..) hd)
    rw [←quot,Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul hj (joint_mild_lower hc hm))
    rw [show z.primeFactors.erase q=z.primeFactors.filter (fun i=>i≠q) by ext;simp [and_comm],Finset.prod_filter,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _)
    intro r h₁
    obtain ⟨hp,dr,_⟩ := Nat.mem_primeFactors.mp h₁
    have h₂ := joint_hept_pos h₁
    have h₃ := Nat.mul_div_cancel' dr
    split
    · rw [quot]
      exact term_mono (by have := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (he _ h₁) (by omega)) h₂;omega)
    rw [Nat.one_mul]
    exact term_mono (by have := Nat.mul_lt_mul_of_pos_right hp.one_lt h₂;omega)
  have hh₁ := Nat.le_sqrt.mpr (by omega : 35*35≤z)
  have hh₂ := le_trans (by decide : 168≤a 35) (term_mono hh₁)
  rw [show 2*2=4 by decide] at hu
  rw [show 1+1=2 by decide] at ht
  have hn : a (z-1)^4<168*Q q z := by omega
  apply Nat.not_lt_of_ge hw
  rw [show a (z-1)^6=a (z-1)^4*a (z-1)^2 by ring]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (positive (by omega))))
  rw [←quot]
  exact le_trans (Nat.mul_le_mul_left _ hr.le) (le_trans (le_of_eq (by ac_rfl))
    (Nat.mul_le_mul_left _ hh₂))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild7_plain
