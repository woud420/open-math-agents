import A211384Track22WideChoice

/-!
# The prime attaining a prime power quotient must be large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Widest.attained (hm : Widest p q z) (h : Peak p q z)
    (hc : ¬IsPrime z) (hu : hasPower (Q p z)) (he : a (p*z)=modulus (p*z)) :
    ∃ r x, IsPrime r ∧ r≠p ∧ q≤r ∧ 1<x ∧ z=r*x ∧
      Q p x=Q p z ∧ Q p (q*x)=Q p z ∧ Nat.Coprime (Q p x) (Q r x) ∧
      ¬Q q z∣Q q x ∧ Peak p r (q*x) := by
  obtain ⟨r,x,hr,hn,hx,hz,h₁,h₂,h₃,h₄,ht⟩ := h.attain hc hu he
  have hl := hm p r (q*x) ht (by rw [hz];ac_rfl)
  rw [hz] at hl
  exact ⟨r,x,hr,hn,Nat.le_of_mul_le_mul_right hl (by omega),hx,hz,h₁,h₂,h₃,h₄,ht⟩

theorem Widest.power_size (hm : Widest p q z) (h : Peak p q z)
    (hc : ¬IsPrime z) (hu : hasPower (Q p z))
    (hz : 24≤z) (hb : 0<b) (hs : (test p q z).oneSided b)
    (hf : (test p q z).fits b) : 4*q≤z := by
  obtain ⟨r,x,hr,_,hl,hx,he,_⟩ := hm.attained h hc hu (h.step_resets hz hb hs hf).2.1
  subst z
  have hh : ¬IsPrime x := fun ht=>h.step_loss (by omega) hr ht hb hs hf
  have h₁ : x≠2 := fun h₂=>hh (by rw [h₂];exact twoPrime)
  have h₂ : x≠3 := fun h₃=>hh (by rw [h₃];exact threePrime)
  rw [Nat.mul_comm r x]
  exact Nat.mul_le_mul (by omega) hl

end A211384Rounding
#print axioms A211384Rounding.Widest.attained
#print axioms A211384Rounding.Widest.power_size
