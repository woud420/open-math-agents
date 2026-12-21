import A211384Track22FiniteOrbitCenterCommon

/-!
# A uniform lower bound on the common part from the opposite quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem orbit_center_lcm (hp : 0<p) (hz : 0<z) (hd : ∀ r∈l,r∣z) :
    l.lcm (fun t=>faceTrim p z (z/t))≤∏ r∈l,Q r (p*(z/r)) := by
  have hh : 0<∏ r∈l,Q r (p*(z/r)) := by
    refine Finset.prod_pos fun r hr=>?_
    have ht := Nat.pos_of_dvd_of_pos (hd r hr) hz
    exact q_pos ht (Nat.mul_pos hp (Nat.div_pos (Nat.le_of_dvd hz (hd r hr)) ht))
  apply Nat.le_of_dvd hh
  apply Finset.lcm_dvd
  intro r hr
  exact Nat.dvd_trans (orbit_center_trim hp hz (hd r hr))
    (Finset.dvd_prod_of_mem (fun r=>Q r (p*(z/r))) hr)

theorem Peak.orbit_center_loss (h : Peak p q z)
    (hl : ∀ r∈l, IsPrime r ∧ r∣z ∧ (q≠2 ∨ ¬2∣r) ∧ rungStretch r k≤q) :
    Q p z^k≤orbitCommon p z l^k*Q q z^l.card := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hz := Nat.zero_lt_of_lt h.base
  have ht := orbit_center_lcm (l:=l) hp hz (fun r hr=>(hl r hr).2.1)
  have ha := residual_mul (Q p z) (l.lcm (fun r=>faceTrim p z (z/r)))
  have hv := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos
    (Finset.lcm_dvd (s:=l) (f:=fun r=>faceTrim p z (z/r))
      (fun r hr=>Nat.dvd_trans (Nat.dvd_mul_right _ (cofaceFree p z (z/r)))
        (dvd_of_eq (face_trim_mul hp hz (Nat.div_dvd_of_dvd (hl r hr).2.1))))) (q_pos hp hz))
    (Nat.gcd_dvd_right (Q p z) _)
  have hh := Nat.pow_le_pow_left (le_trans hv ht) k
  rw [←Finset.prod_pow] at hh
  have he : (∏ r∈l,Q r (p*(z/r))^k)≤Q q z^l.card := by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod'
    intro r hr
    obtain ⟨hr',⟨x,hx⟩,ho,hk⟩ := hl r hr
    subst z
    rw [Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hr'.large)]
    exact h.orbit_center_power hr' ho (Nat.pos_of_mul_pos_left hz) hk
  have hu := Nat.mul_le_mul_left (orbitCommon p z l^k) (le_trans hh he)
  rw [←Nat.mul_pow,orbitCommon,ha] at hu
  exact hu

end A211384Rounding
#print axioms A211384Rounding.orbit_center_lcm
#print axioms A211384Rounding.Peak.orbit_center_loss
