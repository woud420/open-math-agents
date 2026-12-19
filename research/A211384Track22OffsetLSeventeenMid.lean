import A211384Track22OffsetLSeventeenStart

/-!
# The two larger deletions in the seventeenfold row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_seventeen_second (h : Prior n) (hy : 10000≤y) (hz : 6*y≤z)
    (ht : 1000*z≤t) (hn : 2*t<n) (hf : Q 2 y≤b) (hh : Q 2 (17*z)≤b)
    (hj : Q 2 t≤b) :
    Q 17 y≤b^3*Q 3 ((t+2)/3) := by
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<5*(2*y)) (by omega : 0<17*z)
  rw [Nat.mul_left_comm i 5] at h₁ h₂
  have ha := h.off_seventeen_nine (by omega : 2≤y) hi (by omega) hf
  have hb := h.fo_compress (by omega : 1<i*(2*y)) (by decide : 0<9) (by decide : 0<1)
    (.inl (by decide)) (by omega : i*(2*y)≤1*(i*(2*y))) (by omega) h₁ (by omega) hh
  obtain ⟨j,hj',h₃,h₄⟩ := ceil_mul (by omega : 0<3*(i*(2*y))) (by omega : 0<t)
  rw [Nat.mul_left_comm j 3] at h₃ h₄
  have hc := h.fo_compress (by omega : 1<i*(2*y)) (by decide : 0<5) hj' (.inl (by decide))
    (by omega : (t+2)/3≤j*(i*(2*y))) (by omega) (by omega : t≤3*((t+2)/3)) hn hj
  rw [Nat.pow_succ',Nat.pow_two,Nat.mul_assoc b,Nat.mul_assoc b]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.mul_le_mul_left _ hc)))

theorem Prior.off_seventeen_cube (h : Prior n) (hd : 1<d) (ht : 1000*d≤t)
    (hu : t≤2*u) (hv : 100*u≤65*t) (hn : 2*t<n) (hc : Q 2 t≤b) :
    Q 3 d≤b*Q 2 u := by
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<d) (by omega : 0<u)
  exact h.fo_compress hd (by decide : 0<3) hi (.inl (by decide))
    h₁ (by omega) hu hn hc

theorem Prior.off_seventeen_last (h : Prior n) (hz : 2≤z) (ht : 6000*z≤t)
    (hn : 2*t<n) (hg : Q 2 z≤b) (hj : Q 2 t≤b) :
    Q 17 z≤b^3*(Q 2 ((t+1)/2)*Q 2 ((t+1)/2)) := by
  have ha := h.off_seventeen_nine hz (by decide : 0<1) (by omega) hg
  rw [Nat.one_mul,show 9=3*3 from rfl,q_mul (by decide) (by omega : 0<2*z)] at ha
  have hb := h.off_seventeen_cube (by omega : 1<2*z) (by omega : 1000*(2*z)≤t)
    (by omega : t≤2*((t+1)/2)) (by omega) hn hj
  have hc := h.off_seventeen_cube (by omega : 1<3*(2*z)) (by omega : 1000*(3*(2*z))≤t)
    (by omega : t≤2*((t+1)/2)) (by omega) hn hj
  have hd := Nat.mul_le_mul hc hb
  rw [Nat.mul_mul_mul_comm,←Nat.pow_two] at hd
  rw [Nat.pow_succ',Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hd)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_seventeen_second
#print axioms A211384Rounding.Prior.off_seventeen_cube
#print axioms A211384Rounding.Prior.off_seventeen_last
