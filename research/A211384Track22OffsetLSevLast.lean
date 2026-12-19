import A211384Track22OffsetLSevMiddle

/-!
# The final interval at the natural separation threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_sev_cube (h : Prior n) (hd : 1<d) (ht : 5*d≤t)
    (hn : 2*t<n) (hc : Q 2 t≤b) :
    Q 3 d≤b*Q 2 ((t+1)/2) := by
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<2*d) (by omega : 0<t)
  rw [Nat.mul_left_comm i 2] at h₁ h₂
  have he : 3*(i*d)≤2*t := by
    by_cases hs : i≤3
    · have := Nat.mul_le_mul_right d hs;omega
    have := Nat.mul_le_mul_right d (by omega : 4≤i)
    omega
  exact h.fo_compress hd (by decide : 0<3) hi (.inl (by decide))
    (by omega : (t+1)/2≤i*d) he (by omega : t≤2*((t+1)/2)) hn hc

theorem Prior.off_sev_last (h : Prior n) (hz : 2≤z) (ht : 34*z≤t)
    (hn : 2*t<n) (hg : Q 2 z≤b) (hj : Q 2 t≤b) :
    Q 17 z≤b^3*(Q 2 ((t+1)/2)*Q 2 ((t+1)/2)) := by
  have ha := h.off_seventeen_nine hz (by decide : 0<1) (by omega) hg
  rw [Nat.one_mul,show 9=3*3 from rfl,q_mul (by decide) (by omega : 0<2*z)] at ha
  have hb := h.off_sev_cube (by omega : 1<2*z) (by omega : 5*(2*z)≤t) hn hj
  have hc := h.off_sev_cube (by omega : 1<3*(2*z)) (by omega : 5*(3*(2*z))≤t) hn hj
  have hd := Nat.mul_le_mul hc hb
  rw [Nat.mul_mul_mul_comm,←Nat.pow_two] at hd
  rw [Nat.pow_succ',Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hd)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_sev_cube
#print axioms A211384Rounding.Prior.off_sev_last
