import A211384Track22FiniteGreedyOriginForeignPair

/-!
# Upper credits at every deletion retaining the full p part
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_top_on_row (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : CornerIndex z i)
    (hb : 0<b) (ht : Nat.Prime t) (he : OriginMinor (q*p*z) (q*p*i) b)
    (hh : b.factorization t<(multiplier (q*p*i)).factorization t) (hu : ¬p∣z/i) :
    (faceTop p q z i).factorization t≤(modulus (q*p*i)).factorization t+
      b.factorization t*((q*p*z).log2+1) := by
  have h₀ := Nat.mul_pos hq hp
  have h₁ := Nat.mul_pos h₀ hi.1
  have h₂ := Nat.mul_pos h₀ hz
  have h₃ := Nat.mul_pos hq hz
  have h₄ := positive h₃
  have hd : q*z∣q*p*z := Nat.mul_dvd_mul_right (Nat.dvd_mul_right ..) _
  have hv := origin_minor_full h₁ h₂ he hb ht hh h₃ hd (fun h=>by
    rw [Nat.mul_assoc] at h
    apply hu
    rw [Nat.dvd_div_iff_mul_dvd hi.2.2,Nat.mul_comm i]
    exact Nat.dvd_of_mul_dvd_mul_left hq h)
  let y := (modulus (q*p*i)).factorization t+b.factorization t*((q*p*z).log2+1)
  have hs : ∀ j∈facePrefix z i,0<cofaceAsk q p z j :=
    fun _ hj=>face_output_pos hp hq ((face_mem hz).mp hj).1.1
  have hs' : 0<faceAfter p q z i := Nat.pos_of_dvd_of_pos
    (Finset.lcm_dvd (fun _ hj=>Finset.dvd_prod_of_mem _ hj)) (Finset.prod_pos hs)
  have hx : (faceAfter p q z i).factorization t≤y-(a (q*z)).factorization t := by
    apply origin_value_bound hs
    intro j hj
    obtain ⟨hj',hl⟩ := (face_mem hz).mp hj
    have hn : ¬q*p*i∣q*p*j := by
      intro he
      exact Nat.not_le_of_gt hl (Nat.le_of_dvd hj'.1 (Nat.dvd_of_mul_dvd_mul_left h₀ he))
    have hm := Nat.mul_pos h₀ hj'.1
    rw [origin_ask_formula hp hq hz hj',joint_value_residual (positive hm) h₄]
    exact Nat.sub_le_sub_right (origin_minor_full h₁ h₂ he hb ht hh hm
      (Nat.mul_dvd_mul_left _ hj'.2.2) hn) _
  rw [faceTop,origin_value_mul hs' h₄]
  exact le_trans (Nat.add_le_add_right hx _) (Nat.sub_add_cancel hv).le

theorem origin_credit_on_row (hp : 0<p) (hq : 1<q) (hz : 0<z) (hi : CornerIndex z i)
    (hb : 0<b) (he : OriginMinor (q*p*z) (q*p*i) b) (hu : ¬p∣z/i) :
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
  · have hv := origin_top_on_row hp hq' hz hi hb ht he hh hu
    have hm := joint_value_dvd h₅ h₆ hd t
    rw [faceCredit,joint_value_residual (positive h₀) (Nat.lcm_pos h₅ h₄),
      origin_value_lcm h₅ h₄,←multiplier_eq h₀,origin_value_mul h₃ h₆]
    rw [Nat.mul_add,Nat.mul_one] at hv
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_credit_on_row
