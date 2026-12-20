import A211384Track22CofaceWalkPower
import A211384Track22CofaceReflectAll

/-!
# A lower bound for the exceptional factor from disjoint intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.walk_factor (h : Peak p q (r*x)) (hr : 1<r) (hx : 0<x)
    (hz : 3≤r*x) (hp : 2*(2+i)≤p) (hq : 4*((2+i)*(2+i))*r≤q)
    (hd : Q p (r*x)*k<b*Q p (r*x-1)) :
    k^(i+1)<b^(i+1)*cofaceFree q (r*x) x := by
  have ho : p≠2 ∨ ¬2∣r := .inl (by omega)
  have hh := h.joint_project hr ho hx
  have ht := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) hd
  have hu := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le (r*x) 1))
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right x hq :
      4*((2+i)*(2+i))*(r*x)≤q*x)
  have hv := Nat.mul_le_mul_left p (Nat.mul_le_mul_left q (Nat.le_of_lt (lt_index hr hx)))
  rw [←Nat.mul_assoc p q (r*x)] at hv
  have ha := h.before.walk_power (by omega : 1<r*x-1) h.pair.left hp
    (by decide : 0<2) hu hv ht
  have hl : (2+i)*(r*x-1)≤q*x := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0<4)
      (by omega : 0<2+i)))) (by rw [←Nat.mul_assoc 4] at hu;exact hu)
  have hg := h.project_fall hr hx hz ho hd (by omega : 0<2+i) (.inl (by omega)) hl
  have ha' := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono
    (by omega : r*x≤2*(r*x-1)))) ha
  have hc := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hd)
  have hj := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k ha')
    (by rw [Nat.mul_left_comm k];exact Nat.mul_lt_mul_of_pos_left hg (Nat.pow_pos hc) :
      k*(b^i*a ((2+i)*(r*x-1)))<b^i*(b*a (q*x)))
  have hs := Nat.le_of_dvd (positive (by omega : 0<r*x))
    (Nat.gcd_dvd_right (a (q*x)) (a (r*x)))
  rw [←Nat.mul_assoc, Nat.mul_comm k,←Nat.pow_succ,←Nat.mul_assoc,←Nat.pow_succ,
    ←residual_mul (a (q*x)) (a (r*x))] at hj
  apply Nat.lt_of_mul_lt_mul_right (a:=a (r*x))
  rw [Nat.mul_assoc (b^(i+1))]
  exact Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs))

end A211384Rounding
#print axioms A211384Rounding.Peak.walk_factor
