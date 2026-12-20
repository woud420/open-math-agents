import A211384Track22CofaceReflectAll

/-!
# Repeated doubling at half the original base inside one deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_repeat (h : Peak p q (r*x)) (hr : 1<r) (hx : 0<x)
    (ho : p≠2 ∨ ¬2∣r) (hz : 20≤r*x)
    (hu : 2^(k+1)≤u+1) (hq : 4*(u*r)≤3*q) :
    Q 2 ((r*x+1)/2)^k≤cofaceFree q (r*x) x := by
  let t := (r*x+1)/2
  have hp := h.pair.left.large
  have hh : 20*(2*t)≤21*(r*x) := by unfold t;omega
  have hc := Nat.mul_le_mul (show 2*(2*p+1)≤5*p by omega) hh
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 5,Nat.mul_left_comm (2*p+1) 2] at hc
  have hv := Nat.mul_le_mul_left p (Nat.mul_le_mul_right x hq)
  rw [Nat.mul_assoc 4,Nat.mul_assoc 3,Nat.mul_left_comm p 4,Nat.mul_left_comm p 3,
    Nat.mul_assoc u,Nat.mul_left_comm p u] at hv
  have hl := Nat.mul_le_mul_left u (show 3*((2*p+1)*t)≤4*(p*(r*x)) by omega)
  rw [Nat.mul_left_comm u 3,Nat.mul_left_comm u 4] at hl
  have hw : u*((2*p+1)*t)≤p*(q*x) := by omega
  have hu' : 0<u := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k+1 by omega)
    omega
  have ht : 1<t := by unfold t;omega
  have hd := h.reflect_at hr hx ho hu' (by omega : 0<2*p+1) (.inr (by omega)) ht
    (Nat.le_refl _) (by
      have ha := Nat.mul_le_mul_left p (show r*x≤2*t by unfold t;omega)
      rw [Nat.mul_left_comm p 2] at ha
      rw [Nat.succ_mul (2*p),Nat.mul_assoc];omega) hw
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index hr hx)
    (Nat.mul_pos (by omega : 0<p) (Nat.zero_lt_of_lt h.pair.right.large))
  rw [Nat.mul_assoc p q x] at hn
  have hv' := h.before.repeat_odd ht (by decide : 0<1) (by decide) (m:=k) (v:=u*t)
    (by
      have hi := Nat.mul_le_mul_right t hu
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.succ_mul u] at hi
      exact hi)
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (by omega : 0<2*p+1))) hw) hn)
  rw [Nat.one_mul] at hv'
  have ht' := Nat.le_trans (Nat.mul_le_mul_right _ hv') hd
  have he := Nat.le_of_dvd (positive (by omega : 0<r*x))
    (Nat.gcd_dvd_right (a (q*x)) (a (r*x)))
  rw [←residual_mul (a (q*x)) (a (r*x)),Nat.mul_right_comm (residual ..)] at ht'
  have hd' := Nat.le_of_mul_le_mul_right (Nat.le_trans ht' (Nat.mul_le_mul_left _ he))
    (positive (by omega : 0<r*x))
  exact Nat.le_of_mul_le_mul_right hd' (positive (by omega : 0<t))

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_repeat
