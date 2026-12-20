import A211384Track22FiniteJointLossCutSides

/-!
# The same factor divides six earlier numerators and a denominator at the exchanged pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointTwoNew (p q r s w : Nat) :=
  Nat.gcd (jointSix p q r s w) (requirement r s (p*(q*w)))

def jointTwoCost (p q r s w : Nat) :=
  jointTwoNew p q r s w*jointFive p q r s w^2

theorem joint_two_left (hp : 0<p) (hq : 0<q) (hr : 1<r) (hs : 1<s) (hw : 0<w) :
    cornerRaw p q (r*(s*w)) (s*w) (r*w)∣jointTwoCost p q r s w := by
  have hr' := Nat.zero_lt_of_lt hr
  have hs' := Nat.zero_lt_of_lt hs
  have hx := Nat.mul_pos hs' hw
  have hy := Nat.mul_pos hr' hw
  have hv := positive (Nat.mul_pos hp hx)
  have hu := positive (Nat.mul_pos hq hy)
  have hh : 0<cornerRaw p q (r*(s*w)) (s*w) (r*w) :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos hv hu)
  apply (residual_spec hh).mp
  refine Nat.dvd_gcd ((residual_spec hh).mpr (joint_gain_six hp hq hr hs hw)) ?_
  apply corner_take_two hh (corner_cross hp hq hr' hs' hw)
  rw [Nat.pow_two,rise_symmetric hr' hp (Nat.mul_pos hq hw)]
  exact Nat.mul_dvd_mul
    (Nat.dvd_trans (Nat.dvd_lcm_left ..) (Nat.dvd_trans
      (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)))
    (Nat.dvd_trans (Nat.dvd_lcm_left ..) (Nat.dvd_trans
      (Nat.dvd_lcm_right ..) (Nat.dvd_lcm_right ..)))

theorem joint_two_place (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) (hn : r≠s) :
    z=r*(s*(z/(r*s))) ∧ 0<z/(r*s) ∧ z/r=s*(z/(r*s)) ∧ z/s=r*(z/(r*s)) := by
  obtain ⟨hr,hd,hz⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hs,hf,_⟩ := Nat.mem_primeFactors.mp hs
  have hu := ((Nat.coprime_primes hr hs).mpr hn).mul_dvd_of_dvd_of_dvd hd hf
  have hx := (Nat.mul_div_cancel' hu).symm
  have hv := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hu)
    (Nat.mul_pos hr.pos hs.pos)
  rw [Nat.mul_assoc] at hx
  refine ⟨hx,hv,?_,?_⟩
  · exact (congrArg (· /r) hx).trans (Nat.mul_div_cancel_left _ hr.pos)
  rw [Nat.mul_left_comm] at hx
  exact (congrArg (· /s) hx).trans (Nat.mul_div_cancel_left _ hs.pos)

theorem joint_two_cell (hp : 0<p) (hq : 0<q) (hr : r∈z.primeFactors)
    (hs : s∈z.primeFactors) (hn : r≠s) :
    jointCell p q z r s∣jointTwoCost p q r s (z/(r*s)) := by
  obtain ⟨he,hw,hx,hy⟩ := joint_two_place hr hs hn
  have hh := joint_two_left hp hq (Nat.mem_primeFactors.mp hr).1.one_lt
    (Nat.mem_primeFactors.mp hs).1.one_lt hw
  rw [←he,←hx,←hy] at hh
  exact hh

end A211384Rounding
#print axioms A211384Rounding.joint_two_left
#print axioms A211384Rounding.joint_two_place
#print axioms A211384Rounding.joint_two_cell
