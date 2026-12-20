import A211384Track22FiniteGreedyOriginForeignBound

/-!
# Bounding the earlier upper prefix without the current upper index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_face_distinct (hp : 0<p) (hq : 0<q) (hi : 0< i)
    (hh : 1<faceDebit p q z i) : ¬q*p*i∣q*z := by
  intro hd
  rw [Nat.mul_assoc] at hd
  have he := divides (Nat.dvd_of_mul_dvd_mul_left hq hd)
  have hv : faceDebit p q z i∣1 := by
    apply Nat.dvd_trans (Nat.gcd_dvd_left ..)
    rw [face_input_eq hp hi,residual_spec (positive (Nat.mul_pos hp hi)),Nat.one_mul]
    exact Nat.dvd_mul_left_of_dvd he _
  exact Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) hv) hh

theorem origin_ask_formula (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : CornerIndex z i) :
    cofaceAsk q p z i=residual (a (q*p*i)) (a (q*z)) := by
  have hv := positive (Nat.mul_pos (Nat.mul_pos hq hp) hi.1)
  apply Nat.dvd_antisymm
  · rw [coface_ask_spec hq hp hz hi.1 hi.2.2,←residual_spec hv]
  rw [residual_spec hv,←coface_ask_spec hq hp hz hi.1 hi.2.2]

theorem origin_face_top_bound (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : CornerIndex z i)
    (hb : 0<b) (ht : Nat.Prime t) (he : OriginMinor (q*p*z) (q*p*i) b)
    (hh : b.factorization t<(multiplier (q*p*i)).factorization t) (hu : 1<faceDebit p q z i) :
    (faceTop p q z i).factorization t≤(modulus (q*p*i)).factorization t+
      b.factorization t*((q*p*z).log2+1) := by
  have h₀ := Nat.mul_pos hq hp
  have h₁ := Nat.mul_pos h₀ hi.1
  have h₂ := Nat.mul_pos h₀ hz
  have h₃ := Nat.mul_pos hq hz
  have h₄ := positive h₃
  have hd : q*z∣q*p*z := Nat.mul_dvd_mul_right (Nat.dvd_mul_right ..) _
  have hv := origin_minor_full h₁ h₂ he hb ht hh h₃ hd (origin_face_distinct hp hq hi.1 hu)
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

end A211384Rounding
#print axioms A211384Rounding.origin_face_top_bound
