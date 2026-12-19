import A211384Track22InterpPackCharge

/-!
# A small rounded quotient bounds the opposite interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.pack_width (h : Crossing p q z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (ht : (test p q z).first (a (z-1)+2)<2*K p z) :
    a (p*z-1)<Q p z*(a (z-1)+2) := by
  have hz := h.hz
  have he := reset_quotient (h.ridge_reset (by omega) hs hf).1
  have hg : G p q z∣K p z := by rw [←he];exact Nat.gcd_dvd_left ..
  rw [he]
  exact Nat.lt_of_not_ge fun hv=>Nat.not_le_of_lt ht
    (ridge_large_side (pitch_pos h.hp (by omega)) (by omega) hg hv)

theorem Crossing.pack_sides (h : Crossing p q z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (ht : (test p q z).first (a (z-1)+2)<2*K p z)
    (hl : Q p z≤Q p (z-1)) :
    Q p z*interior q z + Q q (z-1)*(interior p z+1) <
      Q p z*(2*Q q (z-1))+a (p*q) := by
  have hz := h.hz
  have hi := h.pack_charge (by omega) hs hf
  have he := h.pack_width hs hf ht
  have hh := term_mono (prev_index h.hp (by omega : 1<z))
  have hu : (Q p (z-1)-Q p z)*a (z-1)+(interior p z+1)≤Q p z*2 := by
    rw [Nat.sub_mul,quot,interior]
    rw [Nat.mul_add] at he
    have := Nat.mul_le_mul_right (a (z-1)) hl
    rw [quot p (z-1)] at this
    omega
  have hv := Nat.mul_le_mul_left (Q q (z-1)) hu
  rw [Nat.mul_add,Nat.mul_left_comm (Q q (z-1)),quot q (z-1),
    Nat.mul_left_comm (Q q (z-1)),Nat.mul_comm (Q q (z-1)) 2] at hv
  omega

theorem Peak.pack_short_right (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (ht : (test 2 q z).second (a (z-1)+2)<2*K q z) :
    interior 2 z ≤ 2*Q 2 (z-1) ∧
    (2*Q 2 (z-1)≤interior 2 z → Q 2 (z-1)*(interior q z+1)<a (2*q)) := by
  obtain ⟨ha,hc⟩ := ((h.crossing (by omega)).ridge_iff (by omega) hs).mp hf
  have hh := h.symm.crossing (by omega)
  have ht' : (test q 2 z).first (a (z-1)+2)<2*K q z := by
    simp only [Test.first,Test.second,test,G] at ht ⊢
    rwa [Nat.gcd_comm]
  have hu := hh.pack_sides (oneSided_swap hs) (hh.reset hc ha (by omega)) ht'
    (Nat.le_of_lt (h.halving_binary hz (by omega) hs hf).1)
  rw [Nat.mul_comm q 2] at hu
  constructor
  · apply Nat.le_of_not_lt
    intro hi
    have hp := h.pair.right.large
    have ho := h.pair.odd
    have hn := lt_index (by decide : 1<2)
      (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
    rw [←Nat.mul_assoc] at hn
    have hv := h.before.halving_binary h.pair.right (by omega) hz hn
    have hw := Nat.mul_le_mul_left (Q q z) (show 2*Q 2 (z-1)+1≤interior 2 z from hi)
    rw [Nat.mul_succ] at hw
    omega
  intro he
  have := Nat.mul_le_mul_left (Q q z) he
  omega

end A211384Rounding
#print axioms A211384Rounding.Crossing.pack_width
#print axioms A211384Rounding.Crossing.pack_sides
#print axioms A211384Rounding.Peak.pack_short_right
