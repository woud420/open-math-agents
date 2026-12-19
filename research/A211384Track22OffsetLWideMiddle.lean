import A211384Track22OffsetLWideRoute

/-!
# The earlier index contributes just three doubling quotients after squaring
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_wide_middle (h : Prior n) (hp : 37≤p) (hq : p≤43) (hy : 10000≤y) (hz : 2*y+100≤z)
    (ht : 6*(p*z)+100≤t) (hn : 2*t<n) (hf : Q 2 y≤b) (hg : Q 2 (p*y)≤b)
    (hi : Q 2 (p*z)≤b) (hu : Q 2 ((t-1)/3)≤b) (hj : Q 2 t≤b) :
    Q p y^2≤b^12*Q 2 ((t+1)/2)^3 := by
  have hpy := Nat.mul_le_mul_right y hp
  have hqy := Nat.mul_le_mul_right y hq
  have hpz := Nat.mul_le_mul_right z hp
  have hzy := Nat.mul_le_mul_left p hz
  rw [Nat.mul_add,Nat.mul_left_comm p 2] at hzy
  obtain ⟨i,d,hi',hd,hd',h₁,h₂,h₃⟩ := off_wide_fit hp hq hy hz
  have ha := h.fo_compress (by omega : 1<2*y) (by decide : 0<3) (by decide : 0<11)
    (.inl (by decide)) (by omega : ((p*y+1)/2)≤11*(2*y)) (by omega)
    (by omega : p*y≤2*(((p*y+1)/2))) (by omega) hg
  have hb := h.off_wide_four (by omega) ht hn hi hu hj hd hi' h₂ h₃
  have hc := h.off_wide_square hy hpy (by omega) hn hu hj
  have hm := Nat.mul_le_mul ha (Nat.mul_le_mul_right (a y) hf)
  rw [quot,quot] at hm
  have hr := Nat.mul_le_mul hb (Nat.le_trans (term_mono (by omega : d≤3*(2*y))) hm)
  rw [quot] at hr
  have hh : Q p y≤b^5*Q 2 ((t+1)/2)*Q 2 (((p*y+1)/2)) := by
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
#print axioms A211384Rounding.Prior.off_wide_middle
