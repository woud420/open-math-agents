import A211384Track22FiniteGreedyOriginMass

/-!
# Every prime deletion above a large increment pays the same residual after cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_extra_source (hp : 0<p) (hi : 0< i) (z d b : Nat) :
    originExtra p z d b i∣residual (originTerm p z d i) b ∧
    originExtra p z d b i∣residual (multiplier (p*i)) b := by
  have h := origin_level_pos hp hi z d
  have hv := positive (Nat.mul_pos hp hi)
  constructor
  · apply corner_restrict h (origin_term_pos hp hi) _ (Nat.dvd_refl _)
    rw [originTerm,tieAt,←residual_cancel hv]
    exact Nat.gcd_dvd_left ..
  exact corner_restrict h (mul_pos_of_step (Nat.mul_pos hp hi)) (Nat.gcd_dvd_right ..)
    (Nat.dvd_refl _)

theorem origin_extra_charge (hp : 0<p) (hi : CornerIndex z i) (hr : r∈(z/i).primeFactors)
    (d b : Nat) :
    originExtra p z d b i∣residual (spanRisePart p z r) (d*b) := by
  have hr' := (Nat.mem_primeFactors.mp hr).2.1
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hrz : r∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
    Nat.dvd_trans hr' hi.complement.2.1, hz.ne'⟩
  have hu : i∣z/r := by
    obtain ⟨j,hj⟩ := hr'
    have hl : z=r*(j*i) := by rw [←Nat.mul_assoc,←hj,Nat.div_mul_cancel hi.2.2]
    rw [hl,Nat.mul_div_cancel_left _ (Nat.mem_primeFactors.mp hr).1.pos]
    exact Nat.dvd_mul_left ..
  have hj := (tie_mass_div hrz).1
  change _ ∣ residual (tieAt p z (z/r)) (d*b)
  rw [residual_cancel (tie_at_pos hp hj)]
  exact Nat.dvd_trans (origin_extra_source hp hi.1 z d b).1
    (corner_restrict (origin_term_pos hp hi.1) (origin_term_pos hp hj)
      (origin_term_dvd hp hi.1 hj hu z d) (Nat.dvd_refl b))

theorem origin_extra_required (hp : 1<p) (hq : 0<q) (hi : CornerIndex z i) (c b : Nat) :
    originExtra p z (originCancel p q z c) b i∣residual (requirement p q z) (c*b) := by
  have hp' := Nat.zero_lt_of_lt hp
  have hz := Nat.zero_lt_of_lt hi.2.1
  have h₀ := origin_term_dvd hp' hi.1 hz hi.2.2 z (originCancel p q z c)
  have he : originTerm p z (originCancel p q z c) z=residual (requirement p q z) c := by
    rw [originTerm,tieAt,originCancel,need_eq hp hq hz,
      ←residual_cancel (q_pos hp' hz),←quot p z]
    conv_lhs =>
      arg 1
      arg 2
      rw [←Nat.one_mul (a z)]
    rw [residual_scale (q_pos hp' hz) (positive hz)]
    have hm : residual (Q p z) 1=Q p z :=
      Nat.dvd_antisymm (residual_dvd ..) (by
        simpa using (residual_spec (v:=1) (q_pos hp' hz)).mp (Nat.dvd_refl _))
    rw [hm]
  have hm : 0<requirement p q z := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.mul_pos (positive (Nat.mul_pos hp' hz)) (positive (Nat.mul_pos hq hz)))
  rw [residual_cancel hm,←he]
  exact Nat.dvd_trans (origin_extra_source hp' hi.1 z (originCancel p q z c) b).1
    (corner_restrict (origin_term_pos hp' hi.1) (origin_term_pos hp' hz) h₀ (Nat.dvd_refl b))

end A211384Rounding
#print axioms A211384Rounding.origin_extra_source
#print axioms A211384Rounding.origin_extra_charge
#print axioms A211384Rounding.origin_extra_required
