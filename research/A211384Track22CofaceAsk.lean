import A211384Track22CofaceLift

/-!
# The part of the next quotient that survives both cancellations
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cofaceAsk (p q z i : Nat) :=
  residual (cofaceLift p q z i) (Q p z/cofaceFree p z i)

theorem coface_free_pos (hp : 0<p) (hi : 0< i) : 0<cofaceFree p z i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos hp hi))

theorem coface_free_dvd (hp : 0<p) (hz : 0<z) (hd : i∣z) :
    cofaceFree p z i∣Q p z := coface_between hp hz hd (Nat.dvd_refl _)

theorem coface_ask_spec (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : 0< i) (hd : i∣z) :
    cofaceAsk p q z i∣b ↔ a (p*q*i)∣b*a (p*z) := by
  have h₁ := coface_free_pos (z:=z) hp hi
  have h₂ : 0<cofaceLift p q z i :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hq (Nat.mul_pos hp hi))
  rw [cofaceAsk,residual_spec h₂,←quot p z,←Nat.mul_assoc,
    ←residual_spec (positive (Nat.mul_pos (Nat.mul_pos hp hq) hi)),←coface_dilate hp hq hi]
  conv => rhs; rhs; rw [←Nat.div_mul_cancel (coface_free_dvd hp hz hd),←Nat.mul_assoc]
  rw [Nat.mul_comm (cofaceFree ..)]
  exact ⟨fun h=>Nat.mul_dvd_mul_right h _,Nat.dvd_of_mul_dvd_mul_right h₁⟩

theorem coface_ask_dvd (hp : 0<p) (hq : 1<q) (hz : 0<z)
    (hi : 0< i) (hl : i<z) (hd : i∣z) :
    cofaceAsk p q z i∣K q (p*z) := by
  have hq' := Nat.zero_lt_of_lt hq
  apply (coface_ask_spec hp hq' hz hi hd).mpr
  rw [pitch hq (Nat.mul_pos hp hz),←Nat.mul_assoc,Nat.mul_comm q p]
  have hw := Nat.mul_pos hp hq'
  exact (part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos hw hi)
    (Nat.mul_lt_mul_of_pos_left hl hw) (Nat.mul_dvd_mul_left _ hd)

end A211384Rounding
#print axioms A211384Rounding.coface_free_pos
#print axioms A211384Rounding.coface_free_dvd
#print axioms A211384Rounding.coface_ask_spec
#print axioms A211384Rounding.coface_ask_dvd
