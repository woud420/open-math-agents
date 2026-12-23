import A211384Track22RecoverGridWindow

/-!
# Lower bounds for every final interval from the matching earlier interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.backward (h : FirstTilt n z (2*z) y)
    (hy : 3*z < y) (hb : 1 < b) (hu : b ≤ z)
    (hv : 3*b ≤ v) (ht : z*v < y*b) :
    Q 2 z*(a z-a b) + dropAt z y*a b < a y-a v := by
  obtain ⟨hn,hd,_⟩ := h.binary hy
  have hz := h.base
  have hh := h.previous hb (by omega : 2*b ≤ 2*z) hv (by omega : n-1 < n)
    (by rw [Nat.sub_add_cancel (by omega),hn,Nat.mul_assoc,Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left ht (by decide))
  have hi := hh.trans_lt (Nat.mul_lt_mul_of_pos_right
    (PowerLoss.strict_index (show n-1 < n by omega)) (positive (show 0 < b by omega)))
  rw [hn,←quot 2 z,←quot 2 y,Nat.mul_right_comm (Q 2 y),Nat.mul_right_comm (Q 2 z)] at hi
  have hc := Nat.mul_le_mul_right (a b) hd.le
  have hd' : Q 2 z*a b - Q 2 y*a b = dropAt z y*a b := (Nat.sub_mul ..).symm
  have ht' := Nat.mul_le_mul_left (Q 2 z) (term_mono hu)
  have hx : (Q 2 z*(a z-a b)+dropAt z y*a b)*a y < a (2*z)*(a y-a v) := by
    have hh' : Q 2 z*(a z-a b)+dropAt z y*a b = Q 2 z*a z-Q 2 y*a b := by
      rw [Nat.mul_sub]; omega
    rw [hh',Nat.sub_mul,quot,Nat.mul_sub]
    rw [Nat.mul_right_comm (Q 2 z),quot] at hi
    have hg := Nat.mul_le_mul_right (a y) (show Q 2 y*a b ≤ a (2*z) by rw [←quot 2 z];omega)
    omega
  exact Nat.lt_of_mul_lt_mul_right (hx.trans_le
    (by rw [Nat.mul_comm (a (2*z))]; exact Nat.mul_le_mul_left _ (term_mono (by omega))))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.backward
