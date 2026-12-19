import A211384Track22StepOppose

/-!
# The base must also more than double under the one-sided inequality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem oneSided_swap (hs : (test p q z).oneSided b) :
    (test q p z).oneSided b := by
  simp only [Test.oneSided,Test.first,Test.second,test,T,G,C,L] at hs ⊢
  rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
    Nat.mul_comm (Q q (z-1))]
  exact hs.symm

theorem Peak.step_strict (h : Peak p q z) (hz : 24≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    2*a (z-1)<a z := by
  have ht := h.step_twice hz hb hs hf
  apply Nat.lt_of_le_of_ne ht
  intro he
  have hh := h.step_oppose hz hb hs hf he.symm
  obtain ⟨hl,hr⟩ := ((h.crossing (by omega)).ridge_iff hb hs).mp hf
  have hi := h.symm.step_oppose hz hb (oneSided_swap hs)
    ((h.symm.crossing (by omega)).reset hr hl hb) he.symm
  rw [Nat.mul_comm (a q),Nat.mul_comm (Q q (z-1))] at hi
  omega

theorem Peak.step_resets (h : Peak p q z) (hz : 24≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    a z=modulus z ∧ a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z) := by
  exact ⟨reset_large (by omega) (h.step_strict hz hb hs hf),
    ((h.crossing (by omega)).ridge_iff hb hs).mp hf⟩

end A211384Rounding
#print axioms A211384Rounding.oneSided_swap
#print axioms A211384Rounding.Peak.step_strict
#print axioms A211384Rounding.Peak.step_resets
