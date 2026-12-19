import A211384Track22StepJump
import A211384Track22SourceReduce

/-!
# Greedy moduli when a quotient is constant under prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def Level (p z : Nat) :=
  ∀ r x, IsPrime r → z=r*x → Q p x=Q p z

theorem Level.carry (h : Level p z) (hp : 0<p) (hz : 1<z) :
    Q p z*modulus z ∣ modulus (p*z) := by
  rw [Nat.mul_comm]
  apply modulus_scaled (q_pos hp (by omega)) hz
  intro i hi hl hd
  obtain ⟨r,x,hr,he,hv⟩ := prime_deletion hl hd
  have hx := Nat.pos_of_dvd_of_pos (show x∣z by rw [he];exact Nat.dvd_mul_left ..)
    (by omega)
  rw [←h r x hr he,Nat.mul_comm]
  apply Nat.dvd_trans (Nat.mul_dvd_mul_left _ (divides hv))
  rw [quot,he,Nat.mul_left_comm]
  exact in_modulus hr.large (Nat.mul_pos hp hx)

theorem Level.formula (h : Level p z) (hp : IsPrime p) (hz : 1<z) :
    modulus (p*z)=Nat.lcm (a z) (Q p z*modulus z) := by
  have hp' := hp.large
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (in_modulus hp' (by omega))
    (h.carry (by omega) hz))
  apply (part_spec _ _ _).mpr
  intro i hi hl hd
  by_cases he : i∣z
  · exact Nat.dvd_trans (divides he) (Nat.dvd_lcm_left ..)
  obtain ⟨r,x,hr,_,hf,hv⟩ := side_delete hp hl hd he
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  apply Nat.dvd_trans (divides hv)
  apply Nat.dvd_trans _ (Nat.dvd_lcm_right ..)
  rw [←h r x hr hf,←quot]
  exact Nat.mul_dvd_mul_left _ (by rw [hf];exact in_modulus hr.large hx)

theorem Level.greedy (h : Level p z) (hp : IsPrime p) (hz : 1<z) :
    multiplier (p*z)=Nat.gcd (multiplier z) (Q p z) := by
  have hp' := hp.large
  apply Nat.eq_of_mul_eq_mul_right (modulus_pos (p*z))
  rw [multiplier_eq (Nat.mul_pos (by omega) (by omega)),h.formula hp hz,
    ←multiplier_eq (by omega : 0<z),Nat.lcm_mul_right,←Nat.mul_assoc,Nat.gcd_mul_lcm,
    Nat.mul_comm (multiplier z),Nat.mul_assoc,multiplier_eq (by omega : 0<z),quot]

theorem Level.reset (h : Level p z) (hp : IsPrime p) (hz : 1<z)
    (he : a z=modulus z) : a (p*z)=modulus (p*z) := by
  have h₁ : multiplier z=1 := by
    rw [multiplier,he,Nat.div_self (modulus_pos _)]
  rw [←multiplier_eq (Nat.mul_pos (by have := hp.large;omega : 0<p) (by omega : 0<z)),
    h.greedy hp hz,h₁,Nat.gcd_one_left,Nat.one_mul]

end A211384Rounding
#print axioms A211384Rounding.Level.carry
#print axioms A211384Rounding.Level.formula
#print axioms A211384Rounding.Level.greedy
#print axioms A211384Rounding.Level.reset
