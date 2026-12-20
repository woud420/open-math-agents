import A211384Track22FiniteCornerShort

/-!
# Using uniform doubling to bound the last deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_third (hx : 0<x) (hp : 3≤p) (he : p*x≤3*u) : p*a x≤5*a u := by
  have hh := Nat.mul_le_mul_right x (show 3*(p/3)≤p by omega)
  rw [Nat.mul_assoc] at hh
  have hv := Nat.le_trans (growth.scale hx (p/3)) (term_mono (by omega : p/3*x≤u))
  have hu := Nat.mul_le_mul_right (a x) (by omega : p≤5*(p/3))
  rw [Nat.mul_assoc] at hu
  exact Nat.le_trans hu (Nat.mul_le_mul_left _ hv)

theorem Prior.corner_ninth (h : Prior n) (hx : 0<x) (hp : 11≤p) (he : p*x≤4*u)
    (hu : 192≤u) (hn : u<n) : 37*(p*a x)≤17*a u := by
  have hh := Nat.mul_le_mul_right x (show 8*(p/9)+1≤p by omega)
  rw [Nat.succ_mul,Nat.mul_assoc] at hh
  have hv := Nat.le_trans (growth.scale hx (p/9)) (term_mono (by omega : p/9*x≤u/2))
  have hw := Nat.mul_le_mul_right (a x) (by omega : p≤17*(p/9))
  rw [Nat.mul_assoc] at hw
  have ha := Nat.mul_le_mul_right (a (u/2)) (h.pack_thirtySeven (by omega : 96≤u/2) (by omega))
  rw [quot] at ha
  have hb := Nat.le_trans ha (term_mono (by omega : 2*(u/2)≤u))
  have hf := Nat.le_trans hw (Nat.mul_le_mul_left 17 hv)
  have := Nat.mul_le_mul_left 37 hf
  omega

end A211384Rounding
#print axioms A211384Rounding.corner_third
#print axioms A211384Rounding.Prior.corner_ninth
