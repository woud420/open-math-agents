import A211384Track22OrbitSourceDepth

/-!
# The proper divisor step to a greatest common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_code_split (hz : 0<z) (hy : y∣z) (hn : ¬y∣x)
    (hl : 24*i*(z/y)≤q) :
    ∃ d r, 0<d ∧ 24*i*d≤q ∧ 1<r ∧ y=r*Nat.gcd y x ∧ z=d*y := by
  have hp := Nat.pos_of_dvd_of_pos hy hz
  have ht := Nat.gcd_pos_of_pos_left x hp
  obtain ⟨r,hr⟩ := Nat.gcd_dvd_left y x
  have hs : 1<r := by
    by_cases ha : r=0
    · rw [ha,Nat.mul_zero] at hr;omega
    by_cases ha' : r=1
    · rw [ha',Nat.mul_one] at hr
      exact False.elim (hn (hr ▸ Nat.gcd_dvd_right y x))
    omega
  exact ⟨z/y,r,Nat.div_pos (Nat.le_of_dvd hz hy) hp,hl,hs,hr.trans (Nat.mul_comm ..),
    (Nat.div_mul_cancel hy).symm⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_code_split
