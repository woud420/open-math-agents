import A211384Track22InterpPackThirtySeven
import A211384Track22Placement

/-!
# Controlling every doubling quotient up to half the odd prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.pack_inside (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hl : q*(z-1)≤i) (hu : i<q*z) :
    2*Q 2 i*a (z-1)<a (2*z) := by
  have hv := Nat.mul_le_mul_left (Q 2 i) (term_mono hl)
  rw [quot] at hv
  have ht := gap (Nat.mul_le_mul_left 2 (Nat.le_of_lt hu))
  have hw := Nat.lt_of_le_of_lt hv (by omega : a (2*i)<a (2*(q*z)))
  rw [←quot q (z-1), Nat.mul_left_comm (Q 2 i),
    Nat.mul_left_comm 2 q,←quot q (2*z)] at hw
  have hi := Nat.mul_le_mul_right (Q 2 i*a (z-1)) (Nat.le_of_lt (h.halving_binary hz hb hs hf).2)
  apply Nat.lt_of_mul_lt_mul_left (a:=Q q (2*z))
  rw [Nat.mul_assoc 2,←Nat.mul_assoc (Q q (2*z)) 2,Nat.mul_comm _ 2]
  exact Nat.lt_of_le_of_lt hi hw

theorem Peak.pack_prefix (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hd : 1<d) (hi : 2*d≤q) :
    2*Q 2 d*a (z-1)<a (2*z) := by
  have hh : 0<q*(z-1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨i,hp,ho,hl,ht⟩ := odd_above (by omega : 0<d) hh
  rw [Nat.mul_sub,Nat.mul_one] at ht hh
  have hv := h.before.scale twoPrime hd hp (.inr ho) (by rw [Nat.mul_assoc];omega)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv))
    (h.pack_inside hz hb hs hf hl (by omega))

theorem Peak.pack_prefix_four (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hj : a z≤4*(a (z-1)+2)) (hd : 1<d) (hi : 2*d≤q) :
    Q 2 d*a (z-1)<2*Q 2 z*(a (z-1)+2) := by
  have hw := h.pack_prefix hz hb hs hf hd hi
  rw [←quot] at hw
  have ht := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_left _ hj)
  rw [Nat.mul_left_comm (Q 2 z) 4,Nat.mul_assoc 2] at ht
  rw [Nat.mul_assoc 2]
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_inside
#print axioms A211384Rounding.Peak.pack_prefix
#print axioms A211384Rounding.Peak.pack_prefix_four
