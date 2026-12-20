import A211384Track22FiniteCofaceTailWeight

/-!
# Retaining the least common multiple on the initial interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tailSet (p z m : Nat) := (z.primeFactors.erase p).filter (fun r=>p^(tailCut p z m+1)<r)
def tailPay (p z m : Nat) := ∏ r∈tailSet p z m,spanRisePart p z r

theorem tail_pay_pos (hp : 0<p) : 0<tailPay p z m := by
  apply Finset.prod_pos
  intro r hr
  exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos hp
    (tie_mass_div (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2).1))

theorem Prior.tail_pay (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hc : ¬Nat.Prime z) (m : Nat) : tailPay p z m^m≤a (z-1) :=
  h.tail_weight hp hz hn hc (Finset.filter_subset _ _) (fun _ hi=>(Finset.mem_filter.mp hi).2)

def tailHead (p q z b d m : Nat) :=
  (rungFront p z (tailCut p z m+1)).lcm (jointTag p q z b d)

theorem tail_split (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (b d m : Nat) :
    residual (requirement p q z) (d*b^z.log2) ∣ tailHead p q z b d m*tailPay p z m := by
  apply Nat.dvd_trans (joint_tag_cover hp hq hz ha b d)
  apply Finset.lcm_dvd
  intro r hr
  obtain ⟨hu,hv⟩ := Finset.mem_erase.mp hr
  rcases le_or_gt r (p^(tailCut p z m+1)) with he|he
  · exact dvd_mul_of_dvd_left (Finset.dvd_lcm (f:=jointTag p q z b d)
      (show r∈rungFront p z (tailCut p z m+1) from Finset.mem_filter.mpr ⟨hv,he,hu⟩)) _
  exact dvd_mul_of_dvd_right (Nat.dvd_trans (joint_tag_dvd (Nat.zero_lt_of_lt hp.large) hv)
    (Finset.dvd_prod_of_mem (spanRisePart p z) (show r∈tailSet p z m from
      Finset.mem_filter.mpr ⟨hr,he⟩))) _

end A211384Rounding
#print axioms A211384Rounding.tail_pay_pos
#print axioms A211384Rounding.Prior.tail_pay
#print axioms A211384Rounding.tail_split
