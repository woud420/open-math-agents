import A211384Track22InterpPackThirtySeven
import A211384Track22Placement

/-!
# Comparing the two peak quotients through a common factor of fifty
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.pack_rectangle (h : Prior n) (hz : 96≤z) (hq : 29≤q) (hn : q*z<n) :
    a (4*z)*a (8*q)≤a (q*z)*a 50 := by
  obtain ⟨u,hu,ho,hl,hh⟩ := odd_above (by decide : 0<50) (by omega : 0<4*z)
  obtain ⟨v,hv,hr,ht⟩ := ceil_mul (by decide : 0<50) (by omega : 0<8*q)
  have ha : u*50*20≤101*z := by omega
  have hb : v*50*10≤97*q := by omega
  have hc := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm 101,Nat.mul_comm z q,Nat.mul_mul_mul_comm _ 20,
    Nat.mul_mul_mul_comm u,Nat.mul_comm u v] at hc
  have he : u*(v*50)≤q*z := by
    rw [←Nat.mul_assoc,Nat.mul_comm u v]
    omega
  exact Nat.le_trans (Nat.mul_le_mul (term_mono hl) (term_mono hr))
    (Nat.le_trans (h.product hu hv (by decide : 1<50) (.inl ho) (by omega))
      (Nat.mul_le_mul_right _ (term_mono he)))

theorem Prior.pack_multiplier (h : Prior n) (hz : 96≤z) (hq : 29≤q) (hn : q*z<n) :
    12*(Q 2 z*a (2*q))≤Q q z := by
  have hs := h.pack_rectangle hz hq hn
  have hq' := Nat.mul_le_mul_right z hq
  have hz' := Nat.mul_le_mul_left q hz
  rw [Nat.mul_comm q 96] at hz'
  have ha := Nat.mul_le_mul_right (a (2*z)) (h.pack_thirtySeven (by omega : 96≤2*z) (by omega))
  have hb := Nat.mul_le_mul_right (a (2*q)) (h.shift_twelve (by omega : 29≤2*q) (by omega))
  have hc := Nat.mul_le_mul_right (a (4*q)) (h.pack_thirtySeven (by omega : 96≤4*q) (by omega))
  rw [quot,←Nat.mul_assoc,show 2*2=4 by decide] at ha hb
  rw [quot,←Nat.mul_assoc,show 2*4=8 by decide] at hc
  have ht := Nat.le_trans (Nat.mul_le_mul ha (Nat.le_trans (Nat.mul_le_mul_left _ hb) hc)) hs
  rw [Nat.mul_mul_mul_comm,Nat.mul_left_comm (a (2*z)) 12,show a 50=1302 by decide +kernel] at ht
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot,Nat.mul_assoc,Nat.mul_right_comm (Q 2 z),quot]
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.pack_rectangle
#print axioms A211384Rounding.Prior.pack_multiplier
