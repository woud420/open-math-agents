import A211384Track22OffsetLThirtyFour

/-!
# The earlier index contributes just three doubling quotients after squaring
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_thirty_middle (h : Prior n) (hy : 10000≤y) (hz : 2*y+100≤z)
    (ht : 186*z≤t) (hn : 2*t<n) (hf : Q 2 y≤b) (hg : Q 2 (31*y)≤b)
    (hi : Q 2 (31*z)≤b) (hu : Q 2 ((t-1)/3)≤b) (hj : Q 2 t≤b) :
    Q 31 y^2≤b^12*Q 2 ((t+1)/2)^3 := by
  obtain ⟨i,d,hi',hd,hd',h₁,h₂,h₃⟩ := off_thirty_lower hy hz
  have ha := h.fo_compress (by omega : 1<2*y) (by decide : 0<3) (by decide : 0<10)
    (.inl (by decide)) (by omega : 16*y≤10*(2*y)) (by omega)
    (by omega : 31*y≤2*(16*y)) (by omega) hg
  have hb := h.off_thirty_four (by omega) ht hn hi hu hj hd hi' h₂ h₃
  have hc := h.off_thirty_square hy (by omega) hn hu hj
  have hm := Nat.mul_le_mul ha (Nat.mul_le_mul_right (a y) hf)
  rw [quot,quot] at hm
  have hr := Nat.mul_le_mul hb (Nat.le_trans (term_mono (by omega : d≤3*(2*y))) hm)
  rw [quot] at hr
  have hh : Q 31 y≤b^5*Q 2 ((t+1)/2)*Q 2 (16*y) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
    rw [quot]
    apply Nat.le_trans (Nat.le_trans (term_mono h₁) hr)
    rw [show 5=3+2 by decide,Nat.pow_add,Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  have hs := Nat.pow_le_pow_left hh 2
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul] at hs
  apply Nat.le_trans hs
  apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
  rw [show 12=5*2+2 by decide,Nat.pow_add,Nat.pow_succ _ 2]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_thirty_middle
