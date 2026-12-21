import A211384Track22OrbitInsetSeed

/-!
# The seeds at a prime and its multiples by two, three and four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_inset_side (h : Prior n) (hx : 5 ≤ x) (hn : x*(x-1) < n)
    (hp : IsPrime p) (hd : d=1 ∨ d=2 ∨ d=3 ∨ d=4) (he : x = d*p) :
    2*(a x*a x) < a (x*(x-1)) := by
  by_cases hs : x ≤ 38
  · exact orbit_inset_small hx hs
  have hv := Nat.le_mul_of_pos_right x (by omega : 0 < x-1)
  have hm : a x < 2*a (x-1) := by
    rcases hd with h₁|h₂|h₃|h₄
    · subst d
      rw [Nat.one_mul] at he
      subst p
      have := prime_step hp (by omega)
      have := above (by omega : 1 < x-1)
      omega
    · rw [h₂] at he
      have := h.step_semi twoPrime hp (by omega)
      have := positive (by omega : 0 < x)
      subst x
      omega
    · rw [h₃] at he
      have := h.step_semi threePrime hp (by omega)
      have := positive (by omega : 0 < x)
      subst x
      omega
    rw [h₄] at he
    have hv' := h.step_five (by omega : 19 ≤ x/2) (by omega)
    have hb := Nat.mul_le_mul_right (a (x/2)) hv'
    rw [quot] at hb
    have ht : modulus x ≤ 2*a (x/2) := by rw [he];exact orbit_inset_dyadic hp
    have ha := term_mono (show 2*(x/2) ≤ x by omega)
    have := step_le (by omega : 3 ≤ x)
    have := positive (show 0 < x by omega)
    omega
  have ht := Nat.mul_le_mul_left x (show 2 ≤ x-1 by omega)
  rw [Nat.mul_comm x 2] at ht
  have hh := h.orbit_mesh_neighbor (b:=12) (by omega) hn
    (fun v hl hu _ => h.orbit_inset_twelve (by omega) (by omega))
  have h' := Nat.mul_lt_mul_of_pos_left hm (positive (by omega : 0 < x))
  rw [Nat.mul_left_comm (a x) 2] at h'
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_inset_side
