import A211384Track22OffsetKLeast

/-!
# Small relative jumps force equality for divisor quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- If the step at an offset is small relative to a divisor quotient,
the latter has to stay constant on every available odd dilation. -/
theorem Prior.offset_divisor_eq (h : Prior (p*q*z)) (hz : 1<z) (hk : 1<k)
    (hu : 0<u) (ho : ¬2∣u) (hd : d∣k) (ht : t=k*z+1)
    (hp : 6*k*t≤p) (hq : 4*k*((u*z)*t)≤q) (hl : Q p (q*z)≤Q p z)
    (hs : Q d z*(a t-a (k*z))≤a (k*z)) : Q d (u*z)=Q d z := by
  have hi := Nat.lt_of_lt_of_le hz (Nat.le_mul_of_pos_left z hu)
  have hn := offset_fits hz hk hi ht hp hq
  have hh := h.offset_upper hz hk hi ht hp hq hl
  have hd' := Nat.pos_of_dvd_of_pos hd (by omega)
  obtain ⟨m,he⟩ := hd
  rw [Nat.mul_comm] at he
  have hm := Nat.pos_of_mul_pos_right (by omega : 0<m*d)
  have hx := Nat.lt_of_lt_of_le hz (Nat.le_mul_of_pos_left z hd')
  rw [he,Nat.mul_assoc m d,Nat.mul_left_comm d u] at hn
  have hv := h.row hm hu hx (.inr ho) hn
  rw [Nat.mul_left_comm u d] at hn hv
  have hw := h.row hd' hu hz (.inr ho)
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hm) hn)
  apply Nat.le_antisymm _ hw
  apply Nat.le_of_not_lt
  intro hne
  rw [he,q_mul hd' (by omega)] at hh
  have hb := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right (a z) (Nat.mul_le_mul hv (show Q d z+1≤Q d (u*z) from hne))) hh
  have ha : Q m (d*z)*Q d z*a z=a (k*z) := by rw [he,←q_mul hd' (by omega),quot]
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,ha] at hb
  have hc := Nat.mul_lt_mul_of_pos_left
    (by omega : Q m (d*z)*a z<a t-a (k*z)) (q_pos hd' (by omega : 0<z))
  rw [←Nat.mul_assoc,Nat.mul_comm (Q d z),ha] at hc
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_divisor_eq
