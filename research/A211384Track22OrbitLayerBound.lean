import A211384Track22OrbitLayer

/-!
# A common factor forces room in the final greedy step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_layer_gcd (hp : IsPrime p) (hr : IsPrime r) (hx : 0 < x)
    (hc : cover p r (r*x)) (hd : Q p x ≤ Q p (r*x)) :
    G p r x ≤ multiplier (p*(r*x)) := by
  apply Nat.le_of_mul_le_mul_right _ (q_pos (Nat.zero_lt_of_lt hp.large) hx)
  rw [← orbit_layer_row hp hr hx hc,Nat.mul_comm (G ..)]
  exact Nat.mul_le_mul_right _ hd

theorem orbit_layer_jump (hm : b ≤ multiplier z) (hz : 3 ≤ z) :
    b*(a z - a (z-1)) ≤ a z := by
  have ht := step_le hz
  have hh := Nat.mul_le_mul hm (by omega : a z - a (z-1) ≤ modulus z)
  rw [multiplier_eq (by omega : 0 < z)] at hh
  exact hh

theorem Prior.orbit_layer_jump (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (ho : p ≠ 2 ∨ r ≠ 2) (hx : 1 < x) (hc : cover p r (r*x))
    (hn : p*(r*x) < n) :
    G p r x*(a (p*(r*x))-a (p*(r*x)-1)) ≤ a (p*(r*x)) := by
  have hv := h p r x ⟨hp,hr,ho⟩ hx (by rwa [Nat.mul_assoc])
  have hh := lt_index hr.large (by omega : 0 < x)
  have := lt_index hp.large (by omega : 0 < r*x)
  exact A211384Rounding.orbit_layer_jump (orbit_layer_gcd hp hr (by omega) hc hv) (by omega)

theorem orbit_layer_drop (hp : IsPrime p) (hr : IsPrime r) (hx : 0 < x)
    (hc : cover p r (r*x)) :
    Q p (r*x) < Q p x ↔ multiplier (p*(r*x)) < G p r x := by
  have hp₀ := q_pos (Nat.zero_lt_of_lt hp.large) hx
  have hg : 0 < G p r x := Nat.gcd_pos_of_pos_left _ hp₀
  rw [← Nat.mul_lt_mul_right hg,orbit_layer_row hp hr hx hc,
    Nat.mul_comm (Q p x),Nat.mul_lt_mul_right hp₀]

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_gcd
#print axioms A211384Rounding.orbit_layer_jump
#print axioms A211384Rounding.Prior.orbit_layer_jump
#print axioms A211384Rounding.orbit_layer_drop
