import A211384Track22OrbitForkRoom

/-!
# When two large divisors have no common source nearby
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_fork_spacing (hz : 1<z) (hx : 0<x)
    (hd : d∣z) (he : x∣z/d) (hd' : j∣z) (he' : x∣z/j)
    (ha : z-1<q*x) (hm : d<j) :
    d*j≤q*(j-d) := by
  have hz' := Nat.zero_lt_of_lt hz
  obtain ⟨r,hr⟩ := he
  obtain ⟨s,hs⟩ := he'
  have hh : d*r*x=z := by
    rw [Nat.mul_assoc,Nat.mul_comm r,←hr,Nat.mul_div_cancel' hd]
  have hi : j*s*x=z := by
    rw [Nat.mul_assoc,Nat.mul_comm s,←hs,Nat.mul_div_cancel' hd']
  have hb := Nat.eq_of_mul_eq_mul_right hx (hh.trans hi.symm)
  have hl : d*r≤q := Nat.le_of_mul_le_mul_right (by omega : d*r*x≤q*x) hx
  have hs' : 0<s := Nat.pos_of_dvd_of_pos (show s∣z from
    ⟨j*x,by rw [←hi,Nat.mul_comm j s,Nat.mul_assoc]⟩) hz'
  have hk := Nat.mul_lt_mul_of_pos_right hm hs'
  have hk' := Nat.lt_of_mul_lt_mul_left (show d*s<d*r by omega)
  have h₂ := Nat.mul_le_mul_left d (show s+1≤r by omega)
  rw [Nat.mul_succ] at h₂
  have h₃ : d≤s*(j-d) := by
    rw [Nat.mul_sub,Nat.mul_comm s j,Nat.mul_comm s d]
    omega
  refine Nat.le_trans (Nat.mul_le_mul_right j h₃) ?_
  rw [Nat.mul_right_comm,Nat.mul_comm s j]
  exact Nat.mul_le_mul_right _ (by omega)

end A211384Rounding
#print axioms A211384Rounding.orbit_fork_spacing
