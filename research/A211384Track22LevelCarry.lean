import A211384Track22LevelExcept

/-!
# Exact modulus with one cofactor outside the constant row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def LevelOn (p r z : Nat) :=
  ∀ i, r∣i → i∣z → Q p i=Q p z

theorem LevelOn.carry (h : LevelOn p r z) (hp : 0<p) (hr : 0<r)
    (hz : r<z) (hd : r∣z) :
    Q p z*CoreMod r z ∣ modulus (p*z) := by
  let t := Q p z
  have ht := q_pos hp (by omega : 0<z)
  have aux (i) (hi : 0<i) (hl : i<z) (hv : i∣z) (hm : r∣i) :
      t*a i ∣ modulus (p*z) := by
    change Q p z*_∣_
    rw [←h i hm hv,quot]
    exact (part_spec (p*z) (p*z) _).mp (Nat.dvd_refl _) _
      (Nat.mul_pos hp hi) (Nat.mul_lt_mul_of_pos_left hl hp) (Nat.mul_dvd_mul_left p hv)
  have he : t ∣ modulus (p*z) := Nat.dvd_trans (Nat.dvd_mul_right ..) (aux r hr hz hd (Nat.dvd_refl _))
  have hv := Nat.mul_div_cancel' he
  rw [←hv]
  apply Nat.mul_dvd_mul_left
  apply (coreMod_spec ..).mpr
  intro i hi hl hd hr
  apply Nat.dvd_of_mul_dvd_mul_left (show 0<t from ht)
  rw [hv]
  exact aux _ hi hl hd hr

theorem LevelOn.formula (h : LevelOn p r (r*x)) (hp : IsPrime p)
    (hr : IsPrime r) (hx : 1<x) :
    modulus (p*(r*x)) = Nat.lcm (a (r*x))
      (Nat.lcm (Q p (r*x)*CoreMod r (r*x)) (a (p*x))) := by
  have h₁ := hp.large
  have h₂ := hr.large
  have hl := lt_index hx (by omega : 0<r)
  rw [Nat.mul_comm x r] at hl
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (in_modulus h₁ (by omega))
    (Nat.lcm_dvd (h.carry (by omega) (by omega) hl (Nat.dvd_mul_right ..)) ?_))
  · apply (part_spec ..).mpr
    intro i hi ht hd
    by_cases hv : i∣r*x
    · exact Nat.dvd_trans (divides hv) (Nat.dvd_lcm_left ..)
    obtain ⟨s,y,hs,_,he,he'⟩ := side_delete hp ht hd hv
    apply Nat.dvd_trans (divides he')
    apply Nat.dvd_trans _ (Nat.dvd_lcm_right ..)
    by_cases ha : r∣y
    · have hy := Nat.pos_of_mul_pos_left (by omega : 0<s*y)
      have hd' : y∣r*x := ⟨s,he.trans (Nat.mul_comm ..)⟩
      have hh : y<r*x := by rw [he];exact lt_index hs.large hy
      rw [←h _ ha hd',←quot]
      exact Nat.dvd_trans (Nat.mul_dvd_mul_left _
        ((coreMod_spec ..).mp (Nat.dvd_refl _) y hy hh hd' ha)) (Nat.dvd_lcm_left ..)
    have hv' := (hr.coprime_of_not_dvd ha).symm.dvd_of_dvd_mul_left
      (by rw [he];exact Nat.dvd_mul_left .. : y∣r*x)
    exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hv')) (Nat.dvd_lcm_right ..)
  rw [Nat.mul_left_comm p r]
  exact in_modulus h₂ (Nat.mul_pos (by omega) (by omega))

end A211384Rounding
#print axioms A211384Rounding.LevelOn.carry
#print axioms A211384Rounding.LevelOn.formula
