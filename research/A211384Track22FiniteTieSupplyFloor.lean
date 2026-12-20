import A211384Track22FiniteTieSupplyTriple

/-!
# Bounding a modulus by the preceding half of the sequence
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_supply_card (hx : 0<x) : x.primeFactors.card≤x.log2 := by
  have ht := Finset.prod_le_prod' (s:=x.primeFactors) (f:=fun _=>2) (g:=fun r=>r)
    (fun _ h=>(Nat.mem_primeFactors.mp h).1.two_le)
  rw [Finset.prod_const] at ht
  have hh := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.le_trans ht hh) Nat.lt_log2_self))

theorem tie_supply_floor (hx : 0<x) (hy : 0<y) (he : x≤2*y) :
    modulus x≤a y^x.log2 := by
  have hh : modulus x∣∏ r∈x.primeFactors, a (x/r) := by
    by_contra! hm
    obtain ⟨r,i,hr,he,hv⟩ := missing_modulus hm
    have hp := hr.large
    have hi : x/r=i := by rw [he,Nat.mul_div_cancel_left _ (by omega)]
    have hm : r∈x.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨i,he⟩,by omega⟩
    rw [←hi] at hv
    exact hv (Finset.dvd_prod_of_mem (fun r=>a (x/r)) hm)
  have ht : ∀ r∈x.primeFactors, 0<x/r ∧ x/r≤y := by
    intro r hr
    obtain ⟨hr,hv,_⟩ := Nat.mem_primeFactors.mp hr
    have hl := Nat.mul_div_cancel' hv
    have := Nat.mul_le_mul_right (x/r) hr.two_le
    exact ⟨Nat.pos_of_mul_pos_left (by omega : 0<r*(x/r)),by omega⟩
  apply Nat.le_trans (Nat.le_of_dvd (Finset.prod_pos fun r hr=>positive (ht r hr).1) hh)
  apply Nat.le_trans (Finset.prod_le_prod' (fun r hr=>term_mono (ht r hr).2))
  rw [Finset.prod_const]
  exact Nat.pow_le_pow_right (positive hy) (tie_supply_card hx)

theorem tie_supply_half (hx : 1<x) (hy : 1<y) (he : x≤2*y) :
    a x≤x*a y^x.log2 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : 3≤x
    · have hv := ih (x-1) (by omega) (by omega) (by omega)
      have ht := Nat.mul_le_mul_left (x-1) (Nat.pow_le_pow_right (positive (by omega : 0<y))
        (five_log_mono (by omega : 0<x-1) (Nat.sub_le ..)))
      have hh := Nat.add_le_add (Nat.le_trans hv ht) (tie_supply_floor (by omega : 0<x) (by omega) he)
      rw [←Nat.succ_mul,show (x-1).succ=x by omega] at hh
      exact Nat.le_trans (step_le h) hh
    rw [show x=2 by omega,show (2:Nat).log2=1 by decide,Nat.pow_one]
    exact Nat.le_trans (term_mono hy) (by omega)

end A211384Rounding
#print axioms A211384Rounding.tie_supply_card
#print axioms A211384Rounding.tie_supply_floor
#print axioms A211384Rounding.tie_supply_half
