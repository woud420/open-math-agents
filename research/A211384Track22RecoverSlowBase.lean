import A211384Track22RecoverSlowCharge

/-!
# A factor strictly below two even at the rounding boundary
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTie.slow_base (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 4*z ≤ 3*q)
    (hd : Q 2 (3*q) < Q 2 z) :
    a z < 2*a ((2*z+2)/3) := by
  obtain ⟨_,_,_,hl,ht⟩ := h.slow_charge hp hz hu hd
  have hn := h.binary.1
  by_cases hb : 2*((2*z+2)/3) ≤ q
  · have hh := h.lower_odd (by decide : 3 ≤ 3) (by omega : 2 < (2*z+2)/3) hb (by omega)
    have hm := term_mono (by omega : 2*z ≤ 3*((2*z+2)/3))
    rw [←quot 2 z,←quot 3 ((2*z+2)/3)] at hm
    have hv := hm.trans_lt (Nat.mul_lt_mul_of_pos_right
      (by omega : Q 3 ((2*z+2)/3) < 2*Q 2 z) (positive (by omega)))
    rw [Nat.mul_comm 2 (Q 2 z),Nat.mul_assoc] at hv
    exact Nat.lt_of_mul_lt_mul_left hv
  obtain ⟨d,he⟩ := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hc := (h.previous (by omega : 1 < d) (by omega : 2*d ≤ q-1)
    (by omega : 3*d ≤ 2*z) (by omega : 3*q-1 < n) (by
      rw [he,Nat.mul_right_comm,show 2*(2*z)=3*q-1 by omega,
        Nat.add_mul,Nat.one_mul]
      omega)).resolve_right (by omega)
  have hg := strict_index (by omega : d < (2*z+2)/3)
  have hh := strict_index (by omega : (2*z+2)/3 < q-1)
  have hf : a q*a d ≤ a (q-1)*a ((2*z+2)/3) := by
    rw [prime_step (prime_iff.mpr hp) (by omega),Nat.add_mul,Nat.one_mul]
    have hx := Nat.mul_le_mul_left (a (q-1)) (show a d+1 ≤ a ((2*z+2)/3) by omega)
    rw [Nat.mul_add,Nat.mul_one] at hx
    omega
  have hv := hc.trans_le (Nat.mul_le_mul_right _ (hl.le.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd.le))))
  rw [←quot 2 z,Nat.mul_assoc (2*Q 2 z)] at hv
  have hw := hv.trans_le (Nat.mul_le_mul_left _ hf)
  rw [Nat.mul_left_comm (a (q-1)),Nat.mul_comm 2 (Q 2 z),Nat.mul_assoc,
      Nat.mul_left_comm 2 (a (q-1))] at hw
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hw)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.slow_base
