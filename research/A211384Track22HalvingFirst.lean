import A211384Track22Halving

/-!
# Halving and bounds for both interior intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem interior_minimum (hq : 1<q) (hz : 1<z) : q-1≤interior q z := by
  have ht := gap (prev_index hq hz)
  have := Nat.le_mul_of_pos_right q (by omega : 0<z)
  rw [Nat.mul_sub,Nat.mul_one] at ht
  unfold interior
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem Crossing.half_cost (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) (hl : p<z)
    (he : Q p (z-1)≤Q p z) :
    Q p z=2*Q p (q*z) ∧ Q p z*(q-1)<a (p*q) := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := h.exact_half hb hs hf hl he
  exact ⟨h₁,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (interior_minimum h.hq (by have := h.hz;omega))) h₂⟩

theorem Crossing.half_first (h : Crossing p q z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) (hl : p<z)
    (hu : 2*Q p z≤a (z-1))
    (ht : (test p q z).first (a (z-1)+2)<2*K p z) :
    Q p (z-1)=Q p z ∧ Q p z=2*Q p (q*z) ∧
    Q p z*interior q z<a (p*q) ∧ interior p z<2*Q p z := by
  have hz := h.hz
  have he := reset_quotient (h.ridge_reset (by omega) hs hf).1
  have hg : G p q z∣K p z := by rw [←he];exact Nat.gcd_dvd_left ..
  have hh : a (p*z-1)<Q p z*(a (z-1)+2) := by
    rw [he]
    exact Nat.lt_of_not_ge fun hv=>Nat.not_le_of_lt ht
      (ridge_large_side (pitch_pos h.hp (by omega)) (by omega) hg hv)
  rw [Nat.mul_add,Nat.mul_comm _ 2] at hh
  have hp : Q p (z-1)≤Q p z := by
    apply Nat.le_of_not_lt
    intro hi
    have hv := Nat.mul_le_mul_right (a (z-1)) (show Q p z+1≤Q p (z-1) by omega)
    rw [Nat.succ_mul,quot] at hv
    have := term_mono (prev_index h.hp (by omega : 1<z))
    omega
  obtain ⟨hp',_,_,_,h₁,h₂⟩ := h.exact_half (by omega) hs hf hl hp
  refine ⟨hp',h₁,h₂,?_⟩
  rw [interior,←quot p (z-1),hp']
  have := q_pos (by have := h.hp;omega : 0<p) (by omega : 0<z)
  omega

end A211384Rounding
#print axioms A211384Rounding.interior_minimum
#print axioms A211384Rounding.Crossing.half_cost
#print axioms A211384Rounding.Crossing.half_first
