import A211384Track22FiniteCofaceMirrorGcd

/-!
# Common factors of two scaled quotients pass to their gcd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem mirror_q_sum (hp : 0<p) (hi : 0< i) (t : Nat) :
    (a (p*i)).factorization t=(Q p i).factorization t+(a i).factorization t := by
  rw [←quot p i,joint_value_mul (q_pos hp hi) (positive hi)]

theorem mirror_q_floor (hp : 0<p) (hi : 0< i) (hg : 0<u) (hd : u∣i)
    (ht : IsPrime t) (hl : p*u≤n) (hr : i≤n) (h₀ : Nat.gcd (p*u) i=u)
    (hm : ¬MirrorClash (p*u) i b t) :
    (Q p u).factorization t ≤ (Q p i).factorization t+mirrorLevy b t n := by
  have hh := mirror_gcd_bound ht (Nat.mul_pos hp hg) hi hl hr hm
  rw [h₀] at hh
  have hv := joint_value_dvd (positive (Nat.mul_pos hp hg)) (positive (Nat.mul_pos hp hi))
    (divides (Nat.mul_dvd_mul_left _ hd)) t
  rw [mirror_q_sum hp hg,mirror_q_sum hp hi] at hv
  rw [mirror_q_sum hp hg] at hh
  omega

theorem mirror_q_common (hp : 0<p) (hi : 0< i) (hj : 0<j)
    (ht : IsPrime t) (hl : p*i≤n) (hr : p*j≤n)
    (hm : ¬MirrorClash (p*i) (p*j) b t) :
    min ((Q p i).factorization t) ((Q p j).factorization t) ≤
      (Q p (Nat.gcd i j)).factorization t+mirrorLevy b t n := by
  have hh := mirror_gcd_bound ht (Nat.mul_pos hp hi) (Nat.mul_pos hp hj) hl hr hm
  have hg := Nat.gcd_pos_of_pos_left j hi
  rw [Nat.gcd_mul_left,mirror_q_sum hp hg,mirror_q_sum hp hi,mirror_q_sum hp hj] at hh
  have hv := joint_value_dvd (positive hg) (positive hi) (divides (Nat.gcd_dvd_left ..)) t
  have hw := joint_value_dvd (positive hg) (positive hj) (divides (Nat.gcd_dvd_right ..)) t
  omega

end A211384Rounding
#print axioms A211384Rounding.mirror_q_sum
#print axioms A211384Rounding.mirror_q_floor
#print axioms A211384Rounding.mirror_q_common
