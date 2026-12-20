import A211384Track22FiniteCofaceSlowTriple
import A211384Track22CofaceSlowCap

/-!
# Counting disjoint growth intervals inside a single doubling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_count {Y U F : Nat} (hy : 36≤Y) (hu : 0<U)
    (hd : Y*F*Y<6*Y^(2*k+8)) (hm : Y^i*U≤6^i*(F*U)) :
    i<4*k+16 := by
  have he : Y^i≤6^i*F := by
    rw [←Nat.mul_assoc] at hm
    exact Nat.le_of_mul_le_mul_right hm hu
  have hv : Y^i≤F^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by exact Nat.pow_pos (by omega : 0<Y) (n:=i))
    rw [←Nat.pow_two]
    apply le_trans (Nat.pow_le_pow_left he _)
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm i, Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have ht : F<Y^(2*k+8) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=6)
    refine lt_of_le_of_lt ?_ hd
    exact le_trans (Nat.mul_le_mul_right _ (by omega : 6≤Y))
      (Nat.le_mul_of_pos_right _ (by omega))
  have hf := lt_of_le_of_lt hv (Nat.pow_lt_pow_left ht (by decide : 2≠0))
  rw [←Nat.pow_mul] at hf
  have := (Nat.pow_lt_pow_iff_right (by omega : 1<Y)).mp hf
  omega

theorem Peak.slow_limit (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 26≤w) (hd : Q p (w+1)*a w<6*Q p w)
    (hc : 0<c) (he : 2*(c+i)≤p) (hu : c+i≤2*c)
    (hy : 4*((c+i)*(c+i))≤q) :
    i<4*w.log2+16 := by
  have ha := step_base_size (by omega : 26≤w+1)
  rw [Nat.add_sub_cancel] at ha
  have hc' := Nat.mul_pos hc (show 0<w by omega)
  have hu' : c*w≤q*(w+1) := by
    have := Nat.le_mul_of_pos_right (c+i) (by omega : 0<c+i)
    exact Nat.mul_le_mul (by omega) (by omega)
  have hl : 20*(c*w)≤p*q*(w+1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) hu'
  have hf := h.slow_cap hp hq (by omega) (by omega) hd
    (by have := Nat.le_mul_of_pos_left w hc;omega : 1<c*w) hl
  have hh := h.before.walk_power (by omega : 1<w) h.pair.left he hc
    (Nat.mul_le_mul hy (show w≤w+1 by omega)) (by rw [Nat.mul_assoc])
    (lt_trans (Nat.mul_lt_mul_of_pos_right h.loss (by omega)) hd)
  have ht : a ((c+i)*w)≤Q 2 (c*w)*a (c*w) := by
    rw [quot,←Nat.mul_assoc]
    exact term_mono (Nat.mul_le_mul_right _ hu)
  exact slow_count (by omega : 36≤a w) (positive hc')
    (lt_of_lt_of_le hf (Nat.mul_le_mul_left _ (slow_triple (by omega) (by omega) le_rfl)))
    (le_trans hh (Nat.mul_le_mul_left _ ht))

end A211384Rounding
#print axioms A211384Rounding.slow_count
#print axioms A211384Rounding.Peak.slow_limit
