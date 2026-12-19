import A211384Track22FourBoundMixedNine

/-!
# Compressing the last deletion twice
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_mixed_nines (h : Prior n) (hz : 10000≤z) (ht : 26*z+100≤t)
    (hn : 26*t<n) (hg : Q 2 z≤b) (hj : Q 2 t≤b) :
    Q 13 z≤b^3*(Q 2 ((547*t+999)/1000)*Q 2 ((601*t+999)/1000)) := by
  obtain ⟨d,i,j,hi,hj',h₁,h₂,h₃,h₄,h₅,h₆⟩ := fb_mixed_nine hz ht
  have ha := h.fo_compress (by omega : 1<d) (by decide : 0<3) hi (.inl (by decide))
    (by omega : (601*t+999)/1000≤i*d) h₄ (by omega : t≤2*((601*t+999)/1000)) (by omega) hj
  have ha' := h.fo_compress (by omega : 1<3*d) (by decide : 0<3) hj' (.inl (by decide))
    (by omega : (547*t+999)/1000≤j*(3*d)) h₆ (by omega : t≤2*((547*t+999)/1000)) (by omega) hj
  have hb := Nat.mul_le_mul_right (a z) hg
  rw [quot] at hb
  have hh := Nat.mul_le_mul_left (Q 9 d) (Nat.le_trans (term_mono h₂) hb)
  rw [quot,Nat.mul_left_comm] at hh
  have hh' := Nat.mul_le_mul ha' ha
  rw [Nat.mul_mul_mul_comm b,←Nat.pow_two,←q_mul (by decide : 0<3) (by omega : 0<d)] at hh'
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot,Nat.pow_succ',Nat.mul_assoc b,Nat.mul_assoc b]
  exact Nat.le_trans (term_mono h₁) (Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ hh')))

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_mixed_nines
