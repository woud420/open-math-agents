import A211384Track22WeakSide

/-!
# An exact criterion for the first nonincrease at a repeated factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem modulus_repeated (hp : IsPrime p) (hz : 0<z) (hc : cover p p z) :
    K p z=1 := by
  apply Nat.eq_one_of_dvd_one
  apply Nat.dvd_of_mul_dvd_mul_right (positive hz)
  rw [pitch hp.large hz,Nat.one_mul]
  apply Classical.byContradiction
  intro hm
  obtain ⟨r,y,hr,he,hn⟩ := missing_modulus hm
  have h₁ := hp.large
  by_cases ha : r=p
  · subst r
    have := Nat.mul_left_cancel (by omega : 0<p) he
    exact hn (by rw [←this];exact Nat.dvd_refl _)
  have hd := (hr.coprime_of_not_dvd fun h => ha
    ((hp.factors r h).resolve_left (by have := hr.large;omega))).dvd_of_dvd_mul_left
      (show r∣p*z from ⟨y,he⟩)
  have hh := (hc r hr.large hd).elim id id
  exact ha (((hr.factors _ hh).resolve_left (by omega)).symm)

theorem quotient_step (hp : 1<p) (hz : 3≤z) (hk : K p z=1) :
    Q p z = a (p*z-1)/a z+1 := by
  rw [quotient_formula hp hz,hk,Nat.one_mul,Nat.mul_one]

theorem repeated_weak_iff (hp : IsPrime p) (hz : 3≤p^k) :
    Q p (p*p^k)≤Q p (p^k) ↔ a (p*p*p^k-1)<Q p (p^k)^2*a (p^k) := by
  have hh := hp.large
  have he := lt_index hh (by omega : 0<p^k)
  have ht := hp.power_cover p (k+1)
  rw [Nat.pow_succ'] at ht
  have hk := modulus_repeated hp (by omega) ht
  rw [quotient_step hh (by omega) hk,Nat.mul_assoc p p,Nat.pow_two,Nat.mul_assoc,
    quot,←Nat.div_lt_iff_lt_mul (positive (by omega : 0<p*p^k))]
  omega

end A211384Rounding
#print axioms A211384Rounding.modulus_repeated
#print axioms A211384Rounding.quotient_step
#print axioms A211384Rounding.repeated_weak_iff
