import A211384Track22OriginSpan
import A211384Track22OriginSharpPeak

/-!
# An upper bound on the jump gives lower bounds before and after the decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_slots_upper (h : Crossing p q z) :
    slots p q z*Q p (q*z)<multiplier (p*q*z)*Q p z := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hc : 0<C p q z := by
    apply Nat.pos_of_mul_pos_right (b:=L p q z)
    rw [C,Nat.div_mul_cancel (pair_mod hp hq (by omega))]
    exact modulus_pos _
  have hg := h.gpos
  have hu : slots p q z*C p q z<G p q z :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) (by omega)
  have he : H p q z*Q p z=G p q z*Q p (q*z) := by
    apply Nat.eq_of_mul_eq_mul_right (positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z)))
    rw [Nat.mul_assoc (G ..),quot,←Nat.mul_assoc p q,balance hp hq hz,
      Nat.mul_assoc (Q p z),quot,Nat.mul_assoc (H ..)]
  apply Nat.lt_of_mul_lt_mul_right (a:=C p q z)
  rw [Nat.mul_right_comm,Nat.mul_right_comm (multiplier ..),top_multiplier hp hq hz,he]
  exact Nat.mul_lt_mul_of_pos_right hu (q_pos (by omega) (Nat.mul_pos (by omega) (by omega)))

def OriginLimit (q z d : Nat) :=
  (a (z-1)+1)^2<Q 2 (q*z)*a d ∧
    slots 2 q z*(a (z-1)+1)^2<multiplier (2*q*z)*Q 2 z*a d

theorem Peak.origin_limit (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (hb : a z≤Q 2 z*a d) :
    OriginLimit q z d := by
  have ht := (h.binary_above_square hz hs hf hh).1
  have hu := Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left _ hb)
  rw [Nat.mul_left_comm (Q 2 (q*z))] at hu
  have hv := Nat.lt_of_mul_lt_mul_left hu
  have hg : 0<slots 2 q z := by have := step_base_size (by omega : 26≤z);omega
  refine ⟨hv,?_⟩
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv hg)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt (origin_slots_upper (h.crossing (by omega))))

theorem Peak.origin_fifteen_limit (h : Peak 2 q (15*t)) (hz : 27≤15*t)
    (hs : (test 2 q (15*t)).oneSided (a (15*t-1)+2))
    (hf : (test 2 q (15*t)).fits (a (15*t-1)+2))
    (hh : a (15*t-1)<2*(slots 2 q (15*t)+1)) (hq : 19≤q) :
    OriginLimit q (15*t) (10*t) :=
  h.origin_limit hz hs hf hh (h.origin_fifteen_span hq)

end A211384Rounding
#print axioms A211384Rounding.origin_slots_upper
#print axioms A211384Rounding.Peak.origin_limit
#print axioms A211384Rounding.Peak.origin_fifteen_limit
