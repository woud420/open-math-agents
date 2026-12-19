import A211384Track22MixedWindow

/-!
# The full sevenfold estimate across one exceptional ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.mixed_full (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y)
    (hz : 2*y+10≤z) (hl : 2*z≤7*y) (ht : 14*z+100≤t) (hn : 14*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b) (hh : Q 2 (7*z)≤b)
    (hu : Q 2 t≤b) (hv : Q 2 (7*t)≤b) :
    Q 7 x^2*Q 7 y*Q 7 z≤b^14*Q 7 t := by
  obtain ⟨i,d,hi,h₁,h₂,h₃,h₄⟩ := mixed_window_x (by omega) ht
  have ha' := h.mixed_overlap hx hy hz hl (by omega) hc hf hg hh h₁ h₂
  have ha'' := h.fo_compress (by omega : 1<d) (by decide : 0<3) hi (.inl (by decide))
    (by omega : (61*t+99)/100≤i*d) h₄ (by omega : t≤2*((61*t+99)/100)) (by omega) hu
  have ha := Nat.le_trans ha' (Nat.mul_le_mul_left _ ha'')
  rw [←Nat.mul_assoc,←Nat.pow_succ] at ha
  obtain ⟨j,e,hj,h₅,h₆,h₇,h₈⟩ := mixed_window_y (by omega) ht
  have hb' := h.mixed_flexible (by omega) (by omega : 14*y≤7*z) (by omega) hf hh h₅ h₆
  have hb'' := h.fo_compress (by omega : 1<e) (by decide : 0<3) hj (.inl (by decide))
    (by omega : (56*t+99)/100≤j*e) h₈ (by omega : t≤2*((56*t+99)/100)) (by omega) hu
  have hb := Nat.le_trans hb' (Nat.mul_le_mul_left _ hb'')
  rw [←Nat.mul_assoc,←Nat.pow_succ] at hb
  have hd := h.mixed_single (by omega) (by omega : 14*z≤t) (by omega) hg hu
  have he := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hd
  rw [Nat.mul_mul_mul_comm (b^8),Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add] at he
  have hf' := Nat.le_trans he (Nat.mul_le_mul_left _ (h.mixed_pack (by omega) hn hv))
  rw [←Nat.mul_assoc,←Nat.pow_succ] at hf'
  exact hf'


end A211384Rounding
#print axioms A211384Rounding.Prior.mixed_full
