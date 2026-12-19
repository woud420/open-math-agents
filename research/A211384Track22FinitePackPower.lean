import A211384Track22FinitePackFactors

/-!
# An explicit power bound for the quotient at every binary base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def packSteps (z r : Nat) := Nat.clog 2 ((z-1+(r-2))/(r-1))

def packHeight (z : Nat) := ∑ r ∈ z.primeFactors, packSteps z r

theorem pack_steps_iff (hr : 2≤r) :
    packSteps z r≤t ↔ z-1≤2^t*(r-1) := by
  rw [packSteps,Nat.clog_le_iff_le_pow (by decide),Nat.div_le_iff_le_mul (by omega)]
  omega

theorem Peak.pack_deletion (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (hr : r∈z.primeFactors) :
    0<Q (z/r) q ∧ Q (z/r) q≤packCeiling z^packSteps z r := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hy : r*(z/r*q)=q*z := by rw [←Nat.mul_assoc,Nat.mul_div_cancel' hd,Nat.mul_comm]
  have hx := Nat.pos_of_mul_pos_left (by rw [hy];exact Nat.mul_pos (by omega) (by omega) :
    0<r*(z/r*q))
  refine ⟨q_pos (Nat.pos_of_mul_pos_right hx) (by omega),?_⟩
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [quot]
  exact h.pack_chain hz hb hs hf hq hp.two_le (Nat.le_of_eq hy)
    ((pack_steps_iff hp.two_le).mp (Nat.le_refl _))

theorem Peak.pack_power (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) : Q z q≤packCeiling z^packHeight z := by
  have hw {r} (hr : r∈z.primeFactors) := h.pack_deletion hz hb hs hf hq hr
  obtain ⟨ha,_,he⟩ := h.step_resets (by omega) hb hs hf
  have hh : 0<packTerms q z := Finset.prod_pos (fun _ hr=>(hw hr).1)
  apply Nat.le_trans (Nat.le_of_dvd hh (pack_terms_dvd (by omega) h.pair.right ha he))
  rw [packHeight,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun _ hr=>(hw hr).2)

end A211384Rounding
#print axioms A211384Rounding.pack_steps_iff
#print axioms A211384Rounding.Peak.pack_deletion
#print axioms A211384Rounding.Peak.pack_power
