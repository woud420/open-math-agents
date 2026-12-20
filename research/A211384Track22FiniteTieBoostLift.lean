import A211384Track22FiniteTieBoostCarry

/-!
# The reset at qz forces an increase at a proper divisor of z
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_lift_modulus (hp : IsPrime q) (_hz : 0<z) (ht : a z∣b*a q)
    (hu : ∀ r i, IsPrime r → z=r*i → Q i q∣b) :
    modulus (q*z)∣b*a q := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,y,hr,he,hh⟩ := missing_modulus hn
  have hq := hp.large
  apply hh
  by_cases h : r=q
  · subst r
    rw [←Nat.mul_left_cancel (by omega : 0<q) he]
    exact ht
  obtain ⟨i,hi⟩ := (hr.coprime_of_not_dvd (fun hd => h
    ((hp.factors r hd).resolve_left (by have := hr.large;omega)))).dvd_of_dvd_mul_left
    (show r∣q*z from ⟨y,he⟩)
  rw [hi,Nat.mul_left_comm] at he
  rw [←Nat.mul_left_cancel (by have := hr.large;omega : 0<r) he,Nat.mul_comm,←quot]
  exact Nat.mul_dvd_mul_right (hu r i hr hi) _

theorem tie_lift_old (_hz : 0<z)
    (hu : ∀ r i, IsPrime r → z=r*i → Q i q∣b) :
    modulus z∣b*a q := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,i,hr,he,hh⟩ := missing_modulus hn
  apply hh
  refine Nat.dvd_trans (divides (Nat.dvd_mul_right i q)) ?_
  rw [←quot]
  exact Nat.mul_dvd_mul_right (hu r i hr he) _

theorem tie_lift_reset (hp : IsPrime q) (hz : 0<z) (ha : a z=modulus z)
    (hm : a (q*z)=modulus (q*z))
    (hu : ∀ r i, IsPrime r → z=r*i → Q i q∣b) :
    Q z q∣b := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive (by have := hp.large;omega : 0<q))
  rw [quot,Nat.mul_comm,hm]
  exact tie_lift_modulus hp hz (by rw [ha];exact tie_lift_old hz hu) hu

theorem tie_carry_divisor (hi : i∣z) (hy : 0<y) : Q i y∣Q z y := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive hy)
  rw [quot,quot]
  exact divides (Nat.mul_dvd_mul_right hi _)

end A211384Rounding
#print axioms A211384Rounding.tie_lift_modulus
#print axioms A211384Rounding.tie_lift_old
#print axioms A211384Rounding.tie_lift_reset
#print axioms A211384Rounding.tie_carry_divisor
