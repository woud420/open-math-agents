import A211384Track22OrbitStrideAbove

/-!
# The exceptional factor dominates a linear power of the jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_stride_factor (h : Peak p q (r*x)) (hr : 0<r)
    (hi : 2≤ i) (hp : 6*i≤p+2) (hw : 6*i≤r*x-1) (hq : 4*(p-1)*i≤q)
    (hl : 2*r<p) :
    a (r*x)^i<a (r*x-1)^i*cofaceFree p (r*x) x := by
  have hz := h.base
  have ht := Nat.le_mul_of_pos_left (r*x-1) (by omega : 0< i)
  have he : 4*(p*(r*x)+i*(r*x-1))≤(p-2*r)*(q*(r*x)) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0<p-2*r))
    have ha := Nat.mul_le_mul_left (p-1) (show 6+1≤4*i by omega)
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm (p-1) 4] at ha
    have hb := Nat.mul_le_mul_right (r*x) (show 4*(p+i)≤q by omega)
    rw [Nat.mul_assoc,Nat.add_mul] at hb
    have hc := Nat.mul_le_mul_left i (show r*x-1≤r*x by omega)
    omega
  have hh := h.orbit_fixed_factor hr (by decide : 0<2) (by omega : 1< i*(r*x-1)) hl he
  have hu : a (r*x)^i≤a (r*x-1)^i*Q 2 (i*(r*x-1)) := by
    generalize r*x=z at *
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
    exact h.orbit_stride_wide hi hp hw hq
  exact Nat.lt_of_le_of_lt hu
    (Nat.mul_lt_mul_of_pos_left hh (Nat.pow_pos (positive (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride_factor
