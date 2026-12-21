import A211384Track22OrbitStrideOdd

/-!
# Repeating the full jump independently of the upper size of the smaller prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_stride_flex (h : Peak p q z) (hw : 1<w) (ho : ¬2∣s)
    (hu : p*z≤s*w) (hc : 0<c)
    (he : ∀ j, c≤j → j<c+i → s*j≤(p-1)*(j+1))
    (hq : 2*(p-1)*((c+i)*w)≤q*z) :
    a z^i*a (c*w)≤a w^i*a ((c+i)*w) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht := Nat.mul_le_mul_left (2*(p-1)) (Nat.mul_le_mul_right w
      (show c+i≤c+i.succ by omega))
    have ha := ih (fun j hj hk=>he j hj (by omega)) (Nat.le_trans ht hq)
    have hh := h.orbit_stride hw (.inl ho) (by omega : 0<c+i)
      (by omega : 0<c+i.succ) hu (he (c+i) (by omega) (by omega)) hq
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc (a w)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
    rw [Nat.mul_left_comm,Nat.mul_left_comm (a w)]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt hh)

theorem Peak.orbit_stride_wide (h : Peak p q (w+1))
    (hi : 2≤ i) (hp : 6*i≤p+2) (hw : 6*i≤w)
    (hq : 4*(p-1)*i≤q) :
    a (w+1)^i≤a w^i*Q 2 (i*w) := by
  obtain ⟨s,ho,hu,he⟩ := orbit_stride_odd hi hp hw
    (odd_prime_not_even h.pair.left (by omega))
  apply Nat.le_of_mul_le_mul_right _
    (positive (Nat.mul_pos (by omega : 0< i) (by omega : 0<w)))
  rw [Nat.mul_assoc (a w^i),quot,←Nat.mul_assoc 2,Nat.two_mul]
  apply h.orbit_stride_flex (by omega) ho hu (by omega) (fun j _ hj=>he j (by omega))
  rw [←Nat.two_mul,←Nat.mul_assoc _ _ w,←Nat.mul_assoc _ _ i,Nat.mul_right_comm 2 (p-1) 2,
    show 2*2=4 by decide,Nat.mul_succ]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hq) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride_flex
#print axioms A211384Rounding.Peak.orbit_stride_wide
