import A211384Track22FiniteGreedyOriginThird

/-!
# Product of the small uncovered divisors on one side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originScreen (p z u v : Nat) :=
  z.primeFactors.filter (fun r=>spanRisePart p z r≤r^u ∨ spanRisePart p z r^v≤z)

def originBudget (p z u v : Nat) :=
  ∏ r∈originScreen p z u v,spanRisePart p z r

theorem origin_budget_pos (hp : 0<p) : 0<originBudget p z u v := by
  apply Finset.prod_pos
  intro r hr
  exact Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hp (tie_mass_div (Finset.mem_filter.mp hr).1).1))

theorem origin_budget_bound (hz : 1<z) (hd : 0<d)
    (ht : z^(2*z.primeFactors.card)≤a (Nat.sqrt z)^d) :
    originBudget p z u (4*d)^8≤(z^u)^8*a (Nat.sqrt z) := by
  let l := originScreen p z u (4*d)
  let F := spanRisePart p z
  let f := fun r=>if r^u<F r then F r else 1
  have hl : l⊆z.primeFactors := Finset.filter_subset _ _
  have hc : (∏ r∈l,f r)^(4*d)≤z^l.card := by
    rw [←Finset.prod_pow,←Finset.prod_const]
    apply Finset.prod_le_prod'
    intro r hr
    unfold f
    split
    · rename_i he
      exact ((Finset.mem_filter.mp hr).2.resolve_left (Nat.not_le_of_gt he))
    rw [Nat.one_pow]
    omega
  have hg : (∏ r∈l,f r)^8≤a (Nat.sqrt z) := by
    by_contra! hh
    have h₀ := Nat.pow_lt_pow_left hh hd.ne'
    rw [←Nat.pow_mul,show 8*d=4*d*2 by omega,Nat.pow_mul] at h₀
    have h₁ := Nat.pow_le_pow_left hc 2
    rw [←Nat.pow_mul z,Nat.mul_comm l.card] at h₁
    exact Nat.not_lt_of_ge (le_trans h₁ (le_trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left _ (Finset.card_le_card hl))) ht)) h₀
  have hv : originBudget p z u (4*d)≤∏ r∈l,r^u*f r := by
    apply Finset.prod_le_prod'
    intro r hr
    unfold f
    split
    · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.mem_primeFactors.mp (hl hr)).1.pos)
    rw [Nat.mul_one]
    exact Nat.le_of_not_lt (by assumption)
  rw [Finset.prod_mul_distrib,Finset.prod_pow] at hv
  have hr := Nat.le_of_dvd (by omega : 0<z) (Nat.dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hl) (Nat.prod_primeFactors_dvd z))
  apply le_trans (Nat.pow_le_pow_left hv _)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hr _) _) hg

end A211384Rounding
#print axioms A211384Rounding.origin_budget_pos
#print axioms A211384Rounding.origin_budget_bound
