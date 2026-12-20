import A211384Track22FiniteCofaceTailCount

/-!
# Bounding any fixed power of the product over distant primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tail_weight (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hc : ¬Nat.Prime z) {l : Finset Nat} (hl : l⊆z.primeFactors.erase p)
    (hr : ∀ r∈l,p^(tailCut p z m+1)<r) :
    (∏ r∈l,spanRisePart p z r)^m≤a (z-1) := by
  let k := tailCut p z m
  have hk : 0<k := Nat.succ_pos _
  have hm := tail_count_cut hp.large (by omega)
    (Finset.Subset.trans hl (Finset.erase_subset _ _)) hr
  have ht : ∀ r∈l,spanRisePart p z r^k≤a (z-1) := by
    intro r hi
    apply le_trans (Nat.le_mul_of_pos_right _ (positive
      (tie_mass_div (Finset.mem_erase.mp (hl hi)).2).1))
    apply h.return_charge_single hp hz hn hc (hl hi)
    have hv : p^(k+1)<r := hr r hi
    split
    · obtain ⟨rfl,_⟩ := ‹p=2 ∧ k≠1›
      exact lt_of_le_of_lt (Nat.sub_le _ _) hv
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp.large) (Nat.le_succ _)) hv
  have ha := Finset.prod_le_prod' ht
  rw [Finset.prod_const,Finset.prod_pow] at ha
  apply le_of_not_gt
  intro he
  have hu := Nat.pow_lt_pow_left he hk.ne'
  rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul] at hu
  have hh := Nat.pow_le_pow_left ha m
  rw [←Nat.pow_mul (a (z-1)),Nat.mul_comm l.card] at hh
  exact Nat.not_lt_of_ge (le_trans hh (Nat.pow_le_pow_right
    (positive (by omega : 0<z-1)) hm.le)) hu

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_weight
