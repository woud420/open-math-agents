import A211384Track22FiniteCofaceTallPower
import A211384Track22FiniteTieSlicePower

/-!
# Only earlier multipliers retaining the full deleted prime power can pay
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def trimRows (p z x : Nat) := tieSupply p z (Nat.lcm (a (p*x)) (a z))
def trimFuel (p z x : Nat) := tieGreedy p (trimRows p z x)

theorem trim_fuel_div (hp : IsPrime p) (hz : 0<z) (hx : x∣z)
    (he : a (p*z)=modulus (p*z)) : faceTrim p z x∣trimFuel p z x := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hx' := Nat.pos_of_dvd_of_pos hx hz
  have hu := coface_free_pos (z:=z) hp' hx'
  apply Nat.dvd_of_mul_dvd_mul_right hu
  rw [face_trim_mul hp' hz hx]
  apply Nat.dvd_of_mul_dvd_mul_right (positive hz)
  rw [quot,he,Nat.mul_assoc,cofaceFree,rise_residual_lcm (positive (Nat.mul_pos hp' hx'))]
  exact tie_supply_dvd hp hz (Nat.dvd_lcm_right ..)

theorem trim_fuel_pos (hp : 0<p) : 0<trimFuel p z x :=
  tie_greedy_pos hp fun _ hi=>(tie_supply_iff.mp hi).1

theorem trim_row_info (hi : i∈trimRows p (r*x) x) :
    CornerIndex (r*x) i ∧ ¬i∣x ∧ ¬p∣r*x/i ∧ ¬a (p*i)∣a (r*x) := by
  obtain ⟨hi,hl,hv,hb⟩ := tie_supply_iff.mp hi
  have hh : ¬a (p*i)∣a (r*x) := fun h=>hb (Nat.dvd_trans h (Nat.dvd_lcm_right ..))
  refine ⟨⟨hi,hl,hv⟩,fun h=>hb (Nat.dvd_trans (divides
    (Nat.mul_dvd_mul_left _ h)) (Nat.dvd_lcm_left ..)),?_,hh⟩
  intro h
  apply hh
  apply divides
  exact Nat.dvd_trans (Nat.mul_dvd_mul_right h i) (by rw [Nat.div_mul_cancel hv])

theorem trim_row_full (hr : IsPrime r) (hi : i∈trimRows p (r*x) x)
    (hk : r^k∣r*x) : r^k∣i := by
  obtain ⟨hd,hx,_,_⟩ := trim_row_info hi
  apply tie_row_power hr hd.2.2 _ hk
  intro he
  apply hx
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.zero_lt_of_lt hr.large)
  exact Nat.dvd_trans (Nat.mul_dvd_mul_right he i) (by rw [Nat.div_mul_cancel hd.2.2])

end A211384Rounding
#print axioms A211384Rounding.trim_fuel_div
#print axioms A211384Rounding.trim_fuel_pos
#print axioms A211384Rounding.trim_row_info
#print axioms A211384Rounding.trim_row_full
