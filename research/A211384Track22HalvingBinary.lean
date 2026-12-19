import A211384Track22HalvingNine

/-!
# A strict inequality for the preceding odd quotient at every binary peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Crossing.strict_row (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (ht : a (p*q)≤Q p z*interior q z) (he : Q p z=G p q z*u) :
    2*T p q z*u<Q p (z-1) := by
  have hz := h.hz
  have hh := h.row_gcd hb hs hf he
  rw [previousRow,Nat.mul_assoc (Q p (z-1)),quot q (z-1)] at hh
  have hq := h.hq
  have hv := term_mono (prev_index hq (by omega : 1<z))
  have hu := Nat.mul_le_mul_right u h.joint_half
  rw [←he] at hu
  apply Nat.lt_of_not_ge
  intro hi
  have hl := Nat.le_trans ht (Nat.mul_le_mul_right _ hu)
  have hj := Nat.mul_le_mul_right (a (q*(z-1))) hi
  have hy := Nat.mul_le_mul_left (2*T p q z*u) hv
  rw [interior,Nat.mul_sub] at hl
  omega

theorem Crossing.strict_previous (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (ht : a (p*q)≤Q p z*(q-1)) :
    Q p z < Q p (z-1) ∧ 2*Q p (q*z)<Q p (z-1) := by
  obtain ⟨u,he⟩ := show G p q z ∣ Q p z from Nat.gcd_dvd_left ..
  have hz := h.hz
  have hq := h.hq
  have hp := h.hp
  have hh := h.strict_row hb hs hf (Nat.le_trans ht (Nat.mul_le_mul_left _
    (interior_minimum hq (by omega)))) he
  have hi : u=deleted p q z := by
    apply Nat.eq_of_mul_eq_mul_left h.gpos
    rw [←he,Nat.mul_comm,G,deleted,residual_mul]
  refine ⟨Nat.lt_of_le_of_lt (by rw [he];exact Nat.mul_le_mul_right _ h.joint_half) hh,?_⟩
  rw [←delete_quot hp hq (by omega),Nat.mul_comm (deleted ..),←hi,←Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (top_bound hp hq hz h.drop))) hh

theorem Prior.halving_binary (h : Prior n) (hq : IsPrime q) (hl : 3≤q)
    (hz : 26≤z) (hn : q*z<n) : a (2*q)≤Q q z := by
  by_cases hh : 7≤q
  · exact h.halving_nine hq hh hz hn
  have ho := odd_prime_not_even hq hl
  have ht := Nat.mul_le_mul_right z hl
  have hu := h.shift_twentyNine (by omega : 24≤z) (by omega)
  have hv := quotient_spacing (by omega : 0<z) (by decide : 0<3) hl
  exact Nat.le_trans (term_mono (by omega : 2*q≤10))
    (by rw [show a 10=21 by decide];omega)

theorem Peak.halving_binary (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) :
    Q q z<Q q (z-1) ∧ 2*Q q (2*z)<Q q (z-1) := by
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have ht := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at ht
  obtain ⟨ha,hc⟩ := ((h.crossing (by omega)).ridge_iff hb hs).mp hf
  have hh := h.symm.crossing (by omega)
  exact hh.strict_previous hb (oneSided_swap hs) (hh.reset hc ha hb) (by
    rw [Nat.mul_comm q 2,Nat.mul_one]
    exact h.before.halving_binary h.pair.right (by omega) hz ht)

end A211384Rounding
#print axioms A211384Rounding.Crossing.strict_row
#print axioms A211384Rounding.Crossing.strict_previous
#print axioms A211384Rounding.Prior.halving_binary
#print axioms A211384Rounding.Peak.halving_binary
