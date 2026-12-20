import A211384Track22FiniteTieMassBound

/-!
# Binary lengths along the greedy recurrence
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieBits (x : Nat) := (a x).log2+1

def tieSum (x : Nat) := ∑ r∈x.primeFactors, tieBits (x/r)

theorem tie_mass_div (hr : r∈x.primeFactors) : 0<x/r ∧ x/r<x := by
  obtain ⟨hr,hv,hn⟩ := Nat.mem_primeFactors.mp hr
  exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hv) hr.pos,Nat.div_lt_self (by omega) hr.one_lt⟩

theorem tie_mass_modulus (hx : 0<x) : modulus x≤2^tieSum x := by
  have hh : modulus x∣∏ r∈x.primeFactors, a (x/r) := by
    by_contra! hm
    obtain ⟨r,i,hr,he,hv⟩ := missing_modulus hm
    have hp := hr.large
    have hi : x/r=i := by rw [he,Nat.mul_div_cancel_left _ (by omega)]
    have hm : r∈x.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨i,he⟩,by omega⟩
    rw [←hi] at hv
    exact hv (Finset.dvd_prod_of_mem (fun r=>a (x/r)) hm)
  apply Nat.le_trans (Nat.le_of_dvd
    (Finset.prod_pos fun _ hr=>positive (tie_mass_div hr).1) hh)
  rw [tieSum,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun r _=>Nat.lt_log2_self.le)

theorem tie_mass_step (hx : 3≤x) :
    tieBits x≤max (tieBits (x-1)) (tieSum x)+1 := by
  let t := max (tieBits (x-1)) (tieSum x)
  have hh : a (x-1)<2^t := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  have ht : modulus x≤2^t := Nat.le_trans (tie_mass_modulus (by omega))
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have he : a x<2^(t+1) := by rw [Nat.pow_succ];have := step_le hx;omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.log2_self_le (positive (by omega : 0<x)).ne') he)

end A211384Rounding
#print axioms A211384Rounding.tie_mass_div
#print axioms A211384Rounding.tie_mass_modulus
#print axioms A211384Rounding.tie_mass_step
