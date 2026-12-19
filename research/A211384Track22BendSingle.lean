import A211384Track22BendBase

/-!
# A single endpoint suffices when neither side equals its modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem before_pitch (hp : 1<p) (hz : 3≤z) (hn : a (p*z)≠modulus (p*z)) :
    K p z*a z≤a (p*z-1) := by
  have ht := lt_index hp (by omega : 0<z)
  have hd := modulus_dvd (by omega : 3≤p*z)
  have hl := Nat.le_of_dvd (positive (by omega : 0<p*z)) hd
  have := Nat.le_of_dvd (by omega : 0<a (p*z)-modulus (p*z))
    (Nat.dvd_sub hd (Nat.dvd_refl _))
  rw [pitch hp (by omega)]
  have := step_le (by omega : 3≤p*z)
  omega

theorem Crossing.single (h : Crossing p q z) (hb : 0<b)
    (hp : a (p*z)≠modulus (p*z)) (hq : a (q*z)≠modulus (q*z))
    (hl : (test p q z).cost b<(test p q z).left*b) :
    ¬(test p q z).fits b := by
  rcases Nat.le_total (a z) b with hs|hs
  · exact (test p q z).below hs hl
  have hh := Nat.mul_le_mul (before_pitch h.hp h.hz hp)
    (Nat.le_trans (Nat.mul_le_mul_left (K q z) hs) (before_pitch h.hq h.hz hq))
  rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc] at hh
  exact (test p q z).decreasing hb hl hh h.valid

theorem Crossing.single_base (h : Crossing p q z)
    (hp : a (p*z)≠modulus (p*z)) (hq : a (q*z)≠modulus (q*z))
    (hl : (test p q z).cost (a (z-1)+2)<(test p q z).left*(a (z-1)+2)) :
    a z=a (z-1)+1 := by
  have hz := h.hz
  have hf := h.single (by omega) hp hq hl
  have hh := h.witness (by omega : 1<z) (Nat.le_refl _) (Nat.one_dvd _) (by
    rwa [show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega])
  exact hh.2.1

end A211384Rounding
#print axioms A211384Rounding.before_pitch
#print axioms A211384Rounding.Crossing.single
#print axioms A211384Rounding.Crossing.single_base
