import A211384Track22RecoverTriSlide

/-!
# Charging at most three copies of the prime term for the shift
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_shift (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hb : 2 < b) (hu : b < q) (hv : 2*q-1 ≤ 3*b)
    (hd : 2 < d) (hm : 2*d ≤ z) (hs : 2*d ≤ b) (hf : b*(2*z) < (3*q+1)*d) :
    Q 2 d*(Q 2 q-3)^2 < (Q 3 q)^2 := by
  obtain ⟨hl,hr⟩ := h.tri_slide hb hu hv hd hm hs hf
  have ho := h.binary.2
  have hn := h.binary.1
  have hh := Nat.mul_le_mul_right (a (3*q)) ho
  rw [quot,←hn] at hh
  have ha := Nat.mul_le_mul_right (a q) (six_price hp).2
  rw [pitch (by decide : 1 < 2) hp.pos] at ha
  have hg := step_le (by omega : 3 ≤ 2*q)
  have hv' : (Q 2 q-3)*a q ≤ a (2*q-1) := by rw [Nat.sub_mul,quot];omega
  have ht := ((Nat.mul_le_mul hv' hv').trans_lt hl).trans_le (Nat.mul_le_mul_right _ hh)
  have hw := Nat.mul_lt_mul_of_pos_left ht (q_pos (by decide : 0 < 2) (by omega : 0 < d))
  have hc := Nat.mul_lt_mul_of_pos_right hr (positive (by omega : 0 < 3*q))
  apply Nat.lt_of_mul_lt_mul_right (a:=a q*a q)
  rw [Nat.mul_assoc,pow_two,pow_two,Nat.mul_mul_mul_comm (Q 2 q-3) (Q 2 q-3),
    Nat.mul_mul_mul_comm (Q 3 q) (Q 3 q),quot]
  exact hw.trans (lt_of_eq_of_lt (by ac_rfl) hc)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_shift
