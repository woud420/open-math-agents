import A211384Track22FiniteGreedyOriginForeignTop

/-!
# A small fresh upper credit requires large overlap with an incomparable greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_credit_bound (hp : 0<p) (hq : 1<q) (hz : 0<z) (hi : CornerIndex z i)
    (hb : 0<b) (he : OriginMinor (q*p*z) (q*p*i) b) (hu : 1<faceDebit p q z i) :
    multiplier (q*p*i)∣faceCredit p q z i*b^((q*p*z).log2+1) := by
  have hq' := Nat.zero_lt_of_lt hq
  have h₀ := Nat.mul_pos (Nat.mul_pos hq' hp) hi.1
  have h₁ := Nat.mul_pos hp hi.1
  have h₂ := face_credit_pos (z:=z) hp hq' hi.1
  have h₃ := mul_pos_of_step h₀
  have h₄ : 0<faceTop p q z i := by
    refine Nat.mul_pos ?_ (positive (Nat.mul_pos hq' hz))
    apply Nat.pos_of_ne_zero
    intro hh
    unfold faceAfter faceNext at hh
    obtain ⟨j,hj,he'⟩ := Finset.lcm_eq_zero_iff.mp hh
    exact (face_output_pos hp hq' ((face_mem hz).mp hj).1.1).ne' he'
  have h₅ := positive h₁
  have h₆ := modulus_pos (q*p*i)
  have hd : a (p*i)∣modulus (q*p*i) := by rw [Nat.mul_assoc];exact in_modulus hq h₁
  apply (Nat.factorization_prime_le_iff_dvd h₃.ne'
    (Nat.mul_pos h₂ (Nat.pow_pos hb)).ne').mp
  intro t ht
  rw [origin_value_mul h₂ (Nat.pow_pos hb),Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul,Nat.mul_comm ((q*p*z).log2+1),Nat.mul_add,Nat.mul_one]
  by_cases hh : b.factorization t<(multiplier (q*p*i)).factorization t
  · have hv := origin_face_top_bound hp hq' hz hi hb ht he hh hu
    have hm := joint_value_dvd h₅ h₆ hd t
    rw [faceCredit,joint_value_residual (positive h₀) (Nat.lcm_pos h₅ h₄),
      origin_value_lcm h₅ h₄,←multiplier_eq h₀,origin_value_mul h₃ h₆]
    rw [Nat.mul_add,Nat.mul_one] at hv
    omega
  omega

theorem origin_face_clash (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hb : 0<b) (hc : 0<c)
    (hh : c*b^((q*p*z).log2+1)*faceCredit p q z i<faceDebit p q z i) :
    c*multiplier (q*p*i)<multiplier (p*i) ∨ ¬OriginMinor (q*p*z) (q*p*i) b := by
  by_cases he : OriginMinor (q*p*z) (q*p*i) b
  · have h₀ := Nat.zero_lt_of_lt hp.large
    have h₁ := face_credit_pos (z:=z) h₀ (Nat.zero_lt_of_lt hq.large) hi.1
    have h₂ := Nat.mul_pos h₁ (Nat.pow_pos hb (n:=((q*p*z).log2+1)))
    have h₃ := lt_of_le_of_lt (Nat.mul_pos hc h₂) (by
      rwa [Nat.mul_comm (faceCredit ..),←Nat.mul_assoc] : c*_ <faceDebit p q z i)
    have hv := Nat.le_of_dvd h₂ (origin_credit_bound h₀ hq.large hz hi hb he h₃)
    left
    apply lt_of_le_of_lt (Nat.mul_le_mul_left c hv)
    rw [Nat.mul_comm (faceCredit ..),←Nat.mul_assoc]
    exact lt_of_lt_of_le hh (Nat.le_of_dvd
      (mul_pos_of_step (Nat.mul_pos h₀ hi.1)) (face_debit_charge hp hz hi))
  exact .inr he

end A211384Rounding
#print axioms A211384Rounding.origin_credit_bound
#print axioms A211384Rounding.origin_face_clash
