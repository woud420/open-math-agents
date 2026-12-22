import A211384Track22FinitePowerCubeCofactor

/-!
# The exponent at D=X+1

For a(p²)=X^(m+1), H is the geometric sum of length m.
We obtain 3 | m and also 4 | m+2 when p is one modulo three.
-/

namespace A211384Rounding.PowerLoss

variable {p m : ℕ}

theorem cube_endpoint_exponent (hp : p.Prime) (hp₇ : 7 ≤ p)
    (ht : a (p^3) = a p*a (p^2)) (hu : a (p^3) = a (p^3-1)+1)
    (hn : ¬Earlier (p^3)) (hj : a (cyclo p) = a (p*(p+1))+(a p+1))
    (hm : a (p^2) = a p^(m+1)) :
    3 ∣ m ∧ (3 ∣ p-1 → 4 ∣ m+2) := by
  have hx := hp.one_lt.trans (above hp.one_lt)
  have h₀ := prime_step (prime_iff.mpr hp) (by omega)
  obtain ⟨H,_,he,_,hz,_,hl⟩ := cube_endpoint hp hp₇ ht hu hn hj
  have hh := geom_sum_mul_add (a p-1) m
  rw [Nat.sub_add_cancel hx.le,Nat.mul_comm] at hh
  rw [hm,pow_succ'] at he
  have h₁ := Nat.eq_of_mul_eq_mul_left (positive hp.pos) he
  rw [h₁] at hh
  have h₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a p-1) (Nat.add_right_cancel hh)
  have h₃ : 3 ∣ a p-1 := by
    rw [h₀,Nat.add_sub_cancel,show 3=a 2 by decide]
    exact divides (orbit_even_pred (prime_iff.mpr hp) (by omega))
  have hr (d : ℕ) (hd : d ∣ a p-1) : H ≡ m [MOD d] := by
    rw [←h₂];exact sum_residue hd hx m
  refine ⟨((hr 3 h₃).dvd_iff (Nat.dvd_refl _)).mp hl,?_⟩
  intro h
  have h₄ : 4 ∣ a p-1 := by rw [h₀,Nat.add_sub_cancel,show 4=a 3 by decide];exact divides h
  have h₅ : 4 ∣ a (cyclo p) := by
    rw [show 4=a 3 by decide]
    apply divides
    have h₆ : p ≡ 1 [MOD 3] := (Nat.modEq_sub hp.one_lt.le).of_dvd h
    have h₇ := (h₆.mul (h₆.add_right 1)).add_right 1
    exact (h₇.dvd_iff (Nat.dvd_refl 3)).mpr (by decide)
  have h₈ : a p ≡ 1 [MOD 4] := (Nat.modEq_sub hx.le).of_dvd h₄
  rw [hj,hz] at h₅
  have h₉ := (h₈.mul (h₈.mul (hr 4 h₄))).add (h₈.add_right 1)
  simpa using (h₉.dvd_iff (Nat.dvd_refl 4)).mp h₅

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_endpoint_exponent
