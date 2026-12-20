import A211384Track22CofaceScale

/-!
# Exact contribution from a deletion to the top modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cofaceFree (p z i : Nat) := residual (a (p*i)) (a z)
def cofaceBase (p z i : Nat) := residual (a z) (a (p*i))
def cofaceLift (p q z i : Nat) :=
  residual (Q q (p*i)) (cofaceBase p z i)

theorem coface_factor (hx : 0<x) (hu : 0<u) :
    residual (u*x) y=residual x y*residual u (residual y x) := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hh : residual y x*Nat.gcd x y=y := by rw [Nat.gcd_comm x y,residual_mul]
  have he : residual x y*Nat.gcd x y=x := residual_mul ..
  have hp := Nat.pos_of_dvd_of_pos (residual_dvd x y) hx
  have hc := residual_coprime_pair (x:=x) (y:=y) hx
  generalize hv : residual x y=v at he hp hc ⊢
  generalize hw : residual y x=w at hh hc ⊢
  have heq : residual (u*x) y=residual (u*v) w := by
    have hl := residual_scale (v:=w) (Nat.mul_pos hu hp) hg
    rwa [Nat.mul_assoc,he,hh] at hl
  rw [heq]
  apply Nat.dvd_antisymm
  · apply (residual_spec (Nat.mul_pos hu hp)).mpr
    rw [Nat.mul_comm u v,Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ ((residual_spec hu).mp (Nat.dvd_refl _))
  have hd := (residual_spec (Nat.mul_pos hu hp) (v:=w)).mp (Nat.dvd_refl _)
  have hv' := hc.dvd_of_dvd_mul_right (Nat.dvd_trans (Nat.dvd_mul_left ..) hd)
  obtain ⟨m,hm⟩ := hv'
  rw [hm, Nat.mul_assoc] at hd
  rw [hm]
  exact Nat.mul_dvd_mul_left _ ((residual_spec hu).mpr
    (Nat.dvd_of_mul_dvd_mul_left hp (by rwa [Nat.mul_comm v u])))

end A211384Rounding
#print axioms A211384Rounding.coface_factor
