import A211384Track22SpanHalf

/-!
# An integral lower bound throughout the final block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.row_le (h : Crossing p q z) (hl : q*(z-1)≤i) :
    previousRow p q z≤Q p i*a i+a (p*q) := by
  have ht := Nat.mul_le_mul_right (a (q*(z-1))) h.previous
  rw [quot p (q*(z-1)),←quot q (z-1),←Nat.mul_assoc] at ht
  rw [previousRow,quot]
  exact Nat.add_le_add_right (Nat.le_trans ht (term_mono (Nat.mul_le_mul_left p hl))) _

theorem Crossing.row_gcd (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (he : Q p z = G p q z*u) :
    2*T p q z*u*a (q*z-1)<previousRow p q z := by
  have ht := h.edge hb hs hf
  rw [he,show T p q z*(G p q z*u*(2*a (q*z-1))) =
    G p q z*(2*T p q z*u*a (q*z-1)) by ac_rfl] at ht
  exact Nat.lt_of_mul_lt_mul_left ht

theorem Crossing.block_bound (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : q*(z-1)≤i) (hu : i<q*z) (hx : a (p*q)≤a i) :
    2*T p q z*Q p z≤G p q z*Q p i := by
  obtain ⟨u,he⟩ := show G p q z ∣ Q p z from Nat.gcd_dvd_left ..
  have ht := Nat.lt_of_lt_of_le (h.row_gcd hb hs hf he) (h.row_le hl)
  have hs' := Nat.mul_le_mul_left (2*T p q z*u) (term_mono (by omega : i≤q*z-1))
  rw [he,Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_not_lt
  intro hi
  have hv := Nat.mul_le_mul_right (a i) (by omega : Q p i+1≤2*T p q z*u)
  rw [Nat.succ_mul] at hv
  omega

theorem Crossing.block_order (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : q*(z-1)≤i) (hu : i<q*z) (hx : a (p*q)≤a i) :
    Q p z≤Q p i ∧ (Q p i≤Q p z → G p q z=2*T p q z ∧
      slots p q z=1 ∧ a (p*q*z)=modulus (p*q*z)) := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hg : 0<G p q z := Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega))
  have ha := h.block_bound hb hs hf hl hu hx
  have hh := h.joint_half
  have hv := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ hh) ha) hg
  refine ⟨hv,fun he => ?_⟩
  rw [Nat.le_antisymm he hv] at ha
  have : 2*T p q z≤G p q z :=
    Nat.le_of_mul_le_mul_right ha (q_pos (by omega) (by omega))
  have hj : slots p q z≤1 := by
    apply Nat.le_of_not_lt
    intro hne
    have := h.step_slots (by omega)
    omega
  exact ⟨by omega,h.step_top hj⟩

end A211384Rounding
#print axioms A211384Rounding.Crossing.row_le
#print axioms A211384Rounding.Crossing.row_gcd
#print axioms A211384Rounding.Crossing.block_bound
#print axioms A211384Rounding.Crossing.block_order
