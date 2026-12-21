import A211384Track22OrbitStride

/-!
# A linear number of successive comparisons for unequal prime sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_stride_power (h : Peak p q z)
    (hw : 1<w) (hu : p*z≤(p+2)*w) (hc : 0<c)
    (hp : 3*(c+i)≤p+2) (hq : 2*(p-1)*((c+i)*w)≤q*z) :
    a z^i*a (c*w)≤a w^i*a ((c+i)*w) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht := Nat.mul_le_mul_left (2*(p-1)) (Nat.mul_le_mul_right w
      (show c+i≤c+i.succ by omega))
    have ha := ih (by omega) (Nat.le_trans ht hq)
    have hl : 3≤p := by omega
    have ho := odd_prime_not_even h.pair.left hl
    have hb : (p+2)*(c+i)≤(p-1)*(c+i.succ) := by
      rw [show p+2=(p-1)+3 by omega,Nat.add_mul,show c+i.succ=(c+i)+1 by omega,
        Nat.mul_succ]
      omega
    have hh := h.orbit_stride hw (.inl (by omega)) (by omega : 0<c+i)
      (by omega : 0<c+i.succ) hu hb hq
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc (a w)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
    rw [Nat.mul_left_comm,Nat.mul_left_comm (a w)]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt hh)

theorem Peak.orbit_stride_double (h : Peak p q z)
    (hw : 1<w) (hu : p*z≤(p+2)*w) (hi : 0< i)
    (hp : 6*i≤p+2) (hq : 4*(p-1)*i*w≤q*z) :
    a z^i≤a w^i*Q 2 (i*w) := by
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hi (by omega : 0<w)))
  rw [Nat.mul_assoc (a w^i),quot,←Nat.mul_assoc 2,Nat.two_mul]
  apply h.orbit_stride_power hw hu hi (by omega)
  rwa [←Nat.two_mul,←Nat.mul_assoc _ _ w,←Nat.mul_assoc _ _ i,Nat.mul_right_comm 2 (p-1) 2,
    show 2*2=4 by decide]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride_power
#print axioms A211384Rounding.Peak.orbit_stride_double
