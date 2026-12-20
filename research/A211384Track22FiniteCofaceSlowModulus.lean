import A211384Track22FiniteTieSupplyFloor
import A211384Track22CofaceSlowFactor

/-!
# Greedy modulus through three times the initial index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_modulus (hx : 0<x) (hw : 1<w) (hl : x≤3*w) :
    modulus x≤a w^(2*x.log2+2) := by
  have hh : modulus x∣a ((x+1)/2)*∏ r∈x.primeFactors.erase 2, a (x/r) := by
    by_contra! hm
    obtain ⟨r,i,hr,he,hv⟩ := missing_modulus hm
    have hp := hr.large
    have hi : x/r=i := by rw [he,Nat.mul_div_cancel_left _ (by omega)]
    by_cases h₂ : r=2
    · subst r
      exact hv (Nat.dvd_mul_right_of_dvd (by rw [show (x+1)/2=i by omega]) _)
    have hm : r∈x.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨i,he⟩,by omega⟩
    rw [←hi] at hv
    exact hv (Nat.dvd_mul_left_of_dvd (Finset.dvd_prod_of_mem (fun r=>a (x/r))
      (Finset.mem_erase.mpr ⟨h₂,hm⟩)) _)
  have ht : ∀ r∈x.primeFactors.erase 2, 0<x/r ∧ x/r≤w := by
    intro r hr
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨hr,hv,_⟩ := Nat.mem_primeFactors.mp hr
    have hg := Nat.mul_div_cancel' hv
    have := hr.two_le
    have := Nat.mul_le_mul_right (x/r) (by omega : 3≤r)
    exact ⟨Nat.pos_of_mul_pos_left (by omega : 0<r*(x/r)),by omega⟩
  have hw' := positive (by omega : 0<w)
  have he : a ((x+1)/2)≤a w^(x.log2+2) := by
    have hl' : (x+1)/2≤a w^2 := by
      rw [Nat.pow_two]
      have := Nat.mul_le_mul_right (a w) (show 2≤a w by
        have := above hw
        omega)
      have := above hw
      omega
    have hm := Nat.pow_le_pow_right hw' (five_log_mono (by omega : 0<(x+1)/2)
      (by omega : (x+1)/2≤x))
    by_cases ha : 1<(x+1)/2
    · rw [Nat.add_comm x.log2,Nat.pow_add]
      exact le_trans (tie_supply_half ha hw (by omega)) (Nat.mul_le_mul hl' hm)
    exact le_trans (term_mono (by omega : (x+1)/2≤w)) (Nat.le_self_pow (by omega) _)
  apply Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (positive (by omega))
    (Finset.prod_pos fun r hr=>positive (ht r hr).1)) hh)
  apply Nat.le_trans (Nat.mul_le_mul he (Finset.prod_le_prod' (fun r hr=>term_mono (ht r hr).2)))
  rw [Finset.prod_const,←Nat.pow_add]
  have hu := le_trans (show (x.primeFactors.erase 2).card≤x.primeFactors.card from Finset.card_erase_le) (tie_supply_card hx)
  exact Nat.pow_le_pow_right hw' (by omega)

end A211384Rounding
#print axioms A211384Rounding.slow_modulus
