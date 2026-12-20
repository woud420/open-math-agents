import A211384Track22FiniteGreedyOriginRetainThreat

/-!
# A lower multiplier outside its prefix contributes to a debit in the repeated-prime case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_face_base_bound (hp : 0<p) (hz : 0<z) (hi : CornerIndex z i)
    (hb : 0<b) (ht : Nat.Prime t) (he : OriginMinor (p*z) (p*i) b)
    (hh : b.factorization t<(multiplier (p*i)).factorization t) (hu : ¬p∣z/i) :
    (faceBase p z i).factorization t≤(modulus (p*i)).factorization t+
      b.factorization t*((p*z).log2+1) := by
  have h₀ := hp
  have h₁ := Nat.mul_pos h₀ hi.1
  have h₂ := Nat.mul_pos h₀ hz
  have h₃ := hz
  have h₄ := positive h₃
  have hd : z∣p*z := Nat.dvd_mul_left ..
  have hv := origin_minor_full h₁ h₂ he hb ht hh h₃ hd (fun h=>hu (by rw [Nat.dvd_div_iff_mul_dvd hi.2.2,Nat.mul_comm i];exact h))
  let y := (modulus (p*i)).factorization t+b.factorization t*((p*z).log2+1)
  have hs : ∀ j∈facePrefix z i,0<cofaceFree p z j :=
    fun _ hj=>tie_at_pos hp ((face_mem hz).mp hj).1.1
  have hs' : 0<faceBefore p z i := Nat.pos_of_dvd_of_pos
    (Finset.lcm_dvd (fun _ hj=>Finset.dvd_prod_of_mem _ hj)) (Finset.prod_pos hs)
  have hx : (faceBefore p z i).factorization t≤y-(a z).factorization t := by
    apply origin_value_bound hs
    intro j hj
    obtain ⟨hj',hl⟩ := (face_mem hz).mp hj
    have hn : ¬p*i∣p*j := by
      intro he
      exact Nat.not_le_of_gt hl (Nat.le_of_dvd hj'.1 (Nat.dvd_of_mul_dvd_mul_left h₀ he))
    have hm := Nat.mul_pos h₀ hj'.1
    rw [cofaceFree,joint_value_residual (positive hm) h₄]
    exact Nat.sub_le_sub_right (origin_minor_full h₁ h₂ he hb ht hh hm
      (Nat.mul_dvd_mul_left _ hj'.2.2) hn) _
  rw [faceBase,origin_value_mul hs' h₄]
  exact le_trans (Nat.add_le_add_right hx _) (Nat.sub_add_cancel hv).le


theorem origin_face_same (hp : 0<p) (hz : 0<z) (hi : CornerIndex z i) :
    faceDebit p p z i=faceInput p z i := by
  have ht : a (p*i)∣faceTop p p z i :=
    Nat.dvd_mul_left_of_dvd (divides (Nat.mul_dvd_mul_left _ hi.2.2)) _
  have hv := (residual_spec (v:=faceTop p p z i) (x:=1) (positive (Nat.mul_pos hp hi.1))).mpr
    (by rw [Nat.one_mul];exact ht)
  rw [←face_debit hp hp hz hi.1] at hv
  rw [faceDebit,Nat.gcd_eq_left]
  apply (residual_spec (x:=1) (face_input_pos hp hi.1)).mp hv |>.trans
  rw [Nat.one_mul]

theorem origin_debit_on_row (hp : 0<p) (hz : 0<z) (hi : CornerIndex z i)
    (hb : 0<b) (he : OriginMinor (p*z) (p*i) b) (hu : ¬p∣z/i) :
    multiplier (p*i)∣faceDebit p p z i*b^((p*z).log2+1) := by
  have h₀ := Nat.mul_pos hp hi.1
  have h₂ := face_debit_pos (z:=z) (q:=p) hp hi.1
  have h₃ := mul_pos_of_step h₀
  have h₄ := face_base_pos (n:=i) hp hz
  have h₆ := modulus_pos (p*i)
  apply (Nat.factorization_prime_le_iff_dvd h₃.ne'
    (Nat.mul_pos h₂ (Nat.pow_pos hb)).ne').mp
  intro t ht
  rw [origin_value_mul h₂ (Nat.pow_pos hb),Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul,Nat.mul_comm ((p*z).log2+1),Nat.mul_add,Nat.mul_one]
  by_cases hh : b.factorization t<(multiplier (p*i)).factorization t
  · have hv := origin_face_base_bound hp hz hi hb ht he hh hu
    rw [origin_face_same hp hz hi,face_input_eq hp hi.1,
      joint_value_residual (positive h₀) h₄,←multiplier_eq h₀,origin_value_mul h₃ h₆]
    rw [Nat.mul_add,Nat.mul_one] at hv
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_debit_on_row
