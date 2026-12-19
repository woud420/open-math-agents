import A211384Track22SpanSuccessor

/-!
# Comparing every admissible multiple of the predecessor with the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.preceding_exact (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) (hp : p<z) :
    2*T p q z*Q p z≤G p q z*Q p (z-1) := by
  obtain ⟨u,he⟩ := show G p q z ∣ Q p z from Nat.gcd_dvd_left ..
  have ht := h.row_gcd hb hs hf he
  rw [previousRow,Nat.mul_assoc (Q ..),quot] at ht
  have hh := Nat.mul_le_mul_left q (by omega : p≤z-1)
  rw [Nat.mul_comm q p] at hh
  have hx := term_mono hh
  have hi := Nat.mul_le_mul_left (2*T p q z*u) (term_mono
    (prev_index h.hq (by have := h.hz;omega : 1<z)))
  rw [he,Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_not_lt
  intro hl
  have hv := Nat.mul_le_mul_right (a (q*(z-1))) (by omega : Q p (z-1)+1≤2*T p q z*u)
  rw [Nat.succ_mul] at hv
  omega

theorem Peak.mesh (h : Peak p q z) (hz : 3≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) (hp : p<z)
    (hd : 0<d) (ho : p≠2 ∨ ¬2∣d) (hl : d*(z-1)<q*z) :
    2*T p q z*Q p z≤G p q z*Q p (d*(z-1)) := by
  have hp' := h.pair.left.large
  exact Nat.le_trans ((h.crossing hz).preceding_exact hb hs hf hp)
    (Nat.mul_le_mul_left _ (h.before.scale h.pair.left (by omega) hd ho
      (by rw [Nat.mul_assoc p q];exact Nat.mul_lt_mul_of_pos_left hl (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Crossing.preceding_exact
#print axioms A211384Rounding.Peak.mesh
