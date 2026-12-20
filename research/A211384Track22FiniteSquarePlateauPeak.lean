import A211384Track22FiniteSquarePlateauRidge

/-!
# Single exponential cutoffs at a passing peak without support restrictions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.grid_price (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hi : 0< i) (hm : 3^i≤2^j) (hr : packCeiling z^j≤r^i) :
    2*(q/2)<2^j*gridBox r := by
  have hq := h.pair.right.large
  have ht := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  exact h.before.grid_ridge (fun y hy hh=>h.pack_ceiling hz hb hs hf hy (by omega))
    hm hr hi (by omega)

theorem Peak.grid_full (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hr : packCeiling z^8≤r^5) : q<256*gridBox r := by
  have hq := h.pair.right.large
  have ht := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  have := h.before.grid_ridge_five (x:=q/2)
    (fun y hy hh=>h.pack_ceiling hz hb hs hf hy (by omega)) hr (by omega)
  omega

theorem Peak.grid_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hr : packCeiling z^8≤r^5) (hq : 256*gridBox r≤q) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>Nat.not_lt_of_ge hq (h.grid_full hz (by omega) hs hf hr)

theorem Peak.grid_odd (h : Peak p q z) (hp : 3≤p)
    (hr : Q p z^8≤r^5) : q*z<512*gridBox r := by
  apply Nat.lt_of_not_ge
  intro he
  exact Nat.not_le_of_lt (h.before.grid_boundary hp (by rw [Nat.mul_assoc]) he hr)
    (Nat.le_of_lt h.loss)

end A211384Rounding
#print axioms A211384Rounding.Peak.grid_price
#print axioms A211384Rounding.Peak.grid_full
#print axioms A211384Rounding.Peak.grid_descent
#print axioms A211384Rounding.Peak.grid_odd
