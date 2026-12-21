import A211384Track22OrbitMeshFactor

/-!
# Every square from nine onward grows strictly faster than the product before a quotient decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_mesh_square (h : Prior n) (hx : 3 ≤ x) (hn : x*x < n) :
    a x*a x < a (x*x) := by
  by_cases hl : x < 20
  · exact orbit_mesh_small hx hl
  obtain ⟨p,k,w,hp,hw,ho,he⟩ := orbit_mesh_factor hx
  let d := p*p^k
  have hd : 1 < d := Nat.lt_of_lt_of_le hp.large
    (Nat.le_mul_of_pos_right p (Nat.pow_pos (by have := hp.large;omega)))
  have hf : x = w*d := he
  have hv := Nat.le_mul_of_pos_left d hw
  have ht := Nat.lt_of_le_of_lt (Nat.mul_le_mul hv hv) (by rw [← hf]; exact hn : (w*d)*(w*d) < n)
  by_cases hs : 3 ≤ d
  · have hg := h.orbit_mesh_power hs ht hp (k:=k) rfl
    have hh := h.orbit_mesh_inherit hd hw ho (by rw [← hf];exact hn)
      (b:=1) (c:=1) (by rw [Nat.one_mul,Nat.one_mul];exact hg)
    rwa [← hf,Nat.one_mul,Nat.one_mul] at hh
  have hh : x = 2*w := by rw [hf, show d=2 by omega,Nat.mul_comm]
  have hb := Nat.mul_le_mul_right x (show 2 ≤ x by omega)
  have hg := h.step_five (by omega : 19 ≤ x) (by omega)
  rw [hh] at hn hg ⊢
  have hm := h.orbit_mesh_twice (by omega) ho hn hg
  have hp' := positive (by omega : 0 < 2*w)
  have := Nat.mul_pos hp' hp'
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_mesh_square
