import A211384Track22FiniteReturnSilentDrop

/-!
# The second source of a binary tie
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_right_source (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) :
    ∃ r, r∈z.primeFactors ∧ r≠q ∧ ¬2∣Q r (q*(z/r)) := by
  have hl := (h.return_tie_loss hz hb hs hf he).1
  have hd : 2∣Q q z := by
    have hv := loss_common (q:=q) (by decide : 0<2) (by omega : 0<z)
    rw [hl] at hv
    exact Nat.dvd_trans hv (Nat.gcd_dvd_right ..)
  obtain ⟨x,u,hu⟩ := side_source h.pair.right (by omega : 0<z)
    (h.step_resets (by omega) hb hs hf).2.2 twoPrime hd
  obtain ⟨r,hr,ht⟩ := prime_factor hu.larger
  have hv : r∣z := Nat.dvd_trans ht (by rw [hu.base];exact Nat.dvd_mul_right ..)
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,hv,by omega⟩,
    fun he=>hu.missing (he ▸ ht), Nat.prime_two.coprime_iff_not_dvd.mp
      (hu.clean_prime (by have := h.pair.right.large; omega) ht (by have := hr.large;omega) (Nat.mul_div_cancel' hv).symm)⟩

theorem return_right_trace (hr : r∈z.primeFactors) (hq : 0<q) (hh : ¬JointSilent 2 (q*z) r)
    (ha : ¬2∣Q r (q*(z/r))) :
    ∃ s i, IsPrime s ∧ (r≠2 ∨ s≠2) ∧ 1< i ∧ r*s*i∣q*z ∧
      2∣Q r i ∧ ¬2∣Q r (s*i) := by
  obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hr
  have hm : r*(q*(z/r))=q*z := by rw [Nat.mul_left_comm,Nat.mul_div_cancel' hd]
  unfold JointSilent at hh
  rw [←hm] at hh
  push Not at hh
  obtain ⟨x,hx,hd,ho,he⟩ := hh
  have h₁ := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
  rw [Nat.mul_div_mul_left _ _ hp.pos] at ho
  have h₂ := Nat.mul_pos hq (Nat.pos_of_ne_zero hz)
  rw [←hm] at h₂
  obtain ⟨s,i,hp,hn,hi,h₃,h₄,h₅⟩ :=
    return_parity_silent hx he h₁ ha (Nat.pos_of_mul_pos_left h₂) ho
  exact ⟨s,i,hp,hn,hi,by rw [←hm,Nat.mul_assoc];exact Nat.mul_dvd_mul_left _ h₃,h₄,h₅⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.return_right_source
#print axioms A211384Rounding.return_right_trace
