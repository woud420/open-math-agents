import A211384Track22OrbitMeshHalf

/-!
# A square ratio above one unless the greedy step has a large modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_mesh_gap (h : Prior n) (hx : 20 ≤ x)
    (hn : x*(x-1) < n) (hm : modulus x ≤ a (x/2)) :
    10*(a x*a x) ≤ 9*a (x*(x-1)) := by
  have hh := Nat.mul_le_mul_left x (by omega : 2 ≤ x-1)
  rw [Nat.mul_comm x 2] at hh
  have ht := h.orbit_mesh_neighbor (b:=5) (by omega) hn
    (fun v hl hu _ => h.step_five (by omega) (by omega))
  have hs := Nat.mul_le_mul_left (a x) (h.orbit_mesh_greedy hx (by omega) hm)
  rw [Nat.mul_left_comm (a x) 2, Nat.mul_left_comm (a x) 3] at hs
  omega

theorem Prior.orbit_mesh_power (h : Prior n) (hx : 3 ≤ x) (hn : x*x < n)
    (hp : IsPrime p) (he : x = p*p^k) : a x*a x < a (x*x) := by
  by_cases hl : x < 20
  · exact orbit_mesh_small hx hl
  have hm : modulus x ≤ a (x/2) := by
    rw [he,power_modulus hp]
    have := Nat.mul_le_mul_right (p^k) hp.large
    exact term_mono (by omega)
  have hv := Nat.mul_le_mul_left x (show x-1 ≤ x by omega)
  have hs := h.orbit_mesh_gap (by omega) (by omega) hm
  have := term_mono hv
  have ha := positive (show 0 < x by omega)
  have := Nat.mul_pos ha ha
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_mesh_gap
#print axioms A211384Rounding.Prior.orbit_mesh_power
