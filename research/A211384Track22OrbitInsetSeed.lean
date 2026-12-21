import A211384Track22OrbitInsetLift

/-!
# The seed estimate uses only the size of the last greedy modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_inset_seed (h : Prior n) (hx : 5 ≤ x) (hn : x*(x-1) < n)
    (hm : modulus x < a (x-1)) : 2*(a x*a x) < a (x*(x-1)) := by
  by_cases hs : x ≤ 38
  · exact orbit_inset_small hx hs
  have ht := Nat.mul_le_mul_left x (show 2 ≤ x-1 by omega)
  rw [Nat.mul_comm x 2] at ht
  have hh := h.orbit_mesh_neighbor (b:=12) (by omega) hn
    (fun v hl hu _ => h.orbit_inset_twelve (by omega) (by omega))
  have := step_le (by omega : 3 ≤ x)
  have hv := Nat.mul_lt_mul_of_pos_left (by omega : a x < 2*a (x-1))
    (positive (by omega : 0 < x))
  rw [Nat.mul_left_comm (a x) 2] at hv
  omega

theorem Prior.orbit_inset_power (h : Prior n) (hx : 5 ≤ x) (hn : x*(x-1) < n)
    (hp : IsPrime p) (he : x = p*p^k) : 2*(a x*a x) < a (x*(x-1)) := by
  apply h.orbit_inset_seed hx hn
  have hi := Nat.mul_le_mul_right (p^k) hp.large
  rw [he,power_modulus hp]
  have := gap (by omega : p^k ≤ p*p^k-1)
  omega

theorem orbit_inset_dyadic (hp : IsPrime p) :
    modulus (4*p) ≤ 2*a (4*p/2) := by
  have hl := hp.large
  have hu : 0 < p := by omega
  have hh : K 2 (2*p) ∣ 2 := by
    apply Classical.byContradiction
    intro he
    obtain ⟨r,x,hr,ho,hx,ht⟩ := factor_missing twoPrime (by omega : 0 < 2*p) he
    have hf := (hr.coprime_of_not_dvd (fun hv =>
      ho ((twoPrime.factors r hv).resolve_left (by have := hr.large;omega)))).dvd_of_dvd_mul_left
      (show r ∣ 2*p from ⟨_,hx⟩)
    have he' := (hp.factors _ hf).resolve_left (by have := hr.large; omega)
    subst r
    rw [Nat.mul_comm 2 p] at hx
    have hw := Nat.mul_left_cancel hu hx
    subst x
    exact ht (Nat.dvd_trans (residual_dvd ..) (by decide : Q 2 2 ∣ 2))
  have hv := Nat.le_of_dvd (by decide : 0 < 2) hh
  rw [show 4*p/2 = 2*p by omega, show 4*p = 2*(2*p) by omega,
    ← pitch (by decide : 1 < 2) (by omega : 0 < 2*p)]
  exact Nat.mul_le_mul_right _ (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_inset_seed
#print axioms A211384Rounding.Prior.orbit_inset_power
#print axioms A211384Rounding.orbit_inset_dyadic
