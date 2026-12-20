import A211384Track22CofaceSlowStack

/-!
# Power bounds for exceptional factors with one fixed side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_factor (h : Peak p q (r*x)) (hr : 1<r) (hx : 0<x)
    (hz : 3≤r*x) (hi : 0<i) (he : p=2*i+1)
    (hq : 2*(p-1)*((i+1)*2^s)*r≤q)
    (hd : Q p (r*x)*k<b*Q p (r*x-1)) :
    k^(i*s+1)<b^(i*s+1)*cofaceFree q (r*x) x := by
  have ho : p≠2 ∨ ¬2∣r := .inl (by omega)
  have hh := h.joint_project hr ho hx
  have ht := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) hd
  have hu' := Nat.mul_le_mul_right x hq
  rw [Nat.mul_assoc _ r x,Nat.mul_assoc (2*(p-1))] at hu'
  have huv := Nat.mul_pos (show 0<i+1 by omega) (Nat.pow_pos (by decide : 0<2) (n:=s))
  have hu := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left (show r*x-1<r*x by omega) huv) (by omega : 0<2*(p-1))) hu'
  have hv := Nat.mul_le_mul_left p (Nat.mul_le_mul_left q (Nat.le_of_lt (lt_index hr hx)))
  rw [←Nat.mul_assoc p q (r*x)] at hv
  have ha := h.before.slow_stack (by omega : 1<r*x-1) h.pair.left hi he hu hv ht
  have hl : (i+1)*2^s*(r*x-1)≤q*x := Nat.le_trans
    (Nat.le_mul_of_pos_left _ (by omega : 0<2*(p-1))) (Nat.le_of_lt hu)
  have hg := h.project_fall hr hx hz ho hd huv (.inl (by omega)) hl
  have ha' := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono
    (show r*x≤(i+1)*(r*x-1) by
      have := Nat.mul_le_mul_right (r*x-1) (show 2≤i+1 by omega)
      omega))) ha
  have hc := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hd)
  have hj := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k ha')
    (by rw [Nat.mul_left_comm k];exact Nat.mul_lt_mul_of_pos_left hg (Nat.pow_pos hc) :
      k*(b^(i*s)*a ((i+1)*2^s*(r*x-1)))<b^(i*s)*(b*a (q*x)))
  have hs := Nat.le_of_dvd (positive (by omega : 0<r*x))
    (Nat.gcd_dvd_right (a (q*x)) (a (r*x)))
  rw [←Nat.mul_assoc, Nat.mul_comm k,←Nat.pow_succ,←Nat.mul_assoc,←Nat.pow_succ,
    ←residual_mul (a (q*x)) (a (r*x))] at hj
  apply Nat.lt_of_mul_lt_mul_right (a:=a (r*x))
  rw [Nat.mul_assoc (b^(i*s+1))]
  exact Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs))

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_factor
