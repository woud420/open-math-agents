import A211384Track22FiniteGreedyOriginWideDebtSelect

/-!
# Charging only the intersection of each top row with the lower divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L : Finset Nat}

def originOuterCost (L : Finset Nat) (z x r : Nat) :=
  originManyCost L z r*a (Nat.gcd r x)

theorem OriginManyRows.outer_above (o : OriginManyRows p z i L) (h : Peak p p z)
    (hb : 0<c) (hr : r∈L) (ht : Nat.Prime t)
    (ha : (originOuterCost L z m r*c^((p*p*z).log2+1)).factorization t<
      (a r).factorization t) :
    ∃ d,OriginOuterMinimal L m (t^(c.factorization t+1)) d ∧ d∣r := by
  have h₁ := (o.row _ hr).1
  have hc : 0<originOuterCost L z m r := Nat.mul_pos (origin_many_cost h.base L r).1
    (positive (Nat.gcd_pos_of_pos_left _ h₁))
  rw [origin_value_mul hc (Nat.pow_pos (hb)),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ha
  obtain ⟨h₁,h₂,h₃⟩ := o.row _ hr
  obtain ⟨d,hd,hd',he,hf⟩ := origin_many_above h₁ h₂.le ht ha
  have hm : ¬d∣m := fun hm=>Nat.not_le_of_gt he (joint_value_dvd (positive hd) hc
    (Nat.dvd_mul_left_of_dvd (divides (Nat.dvd_gcd hd' hm)) _) t)
  apply origin_outer_minimal (u:=d) _ hm hd'
  refine ⟨hd,?_,hf⟩
  intro x hx y hy w hw h₄ h₅ h₆
  by_contra! hn
  by_cases h₈ : r=x
  · subst x
    exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
      (Nat.dvd_mul_right_of_dvd (o.charge hr hy hw hn.1 hn.2.1 hn.2.2 hd' h₅ h₆) _) t)
  by_cases h₉ : r=y
  · subst y
    exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
      (Nat.dvd_mul_right_of_dvd (o.charge hr hx hw hn.1.symm hn.2.2 hn.2.1 hd' h₄ h₆) _) t)
  exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
    (Nat.dvd_mul_right_of_dvd (o.charge hr hx hy h₈ h₉ hn.1 hd' h₄ h₅) _) t)

end A211384Rounding
#print axioms A211384Rounding.OriginManyRows.outer_above
