import A211384Track22FiniteGreedyOriginNineteenChain

/-!
# An upper bound depending only on the number of smaller prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originShortTerm (p z i : Nat) :=
  if i=p then a (z/i) else a (p*(z/i))

theorem origin_short_at (hz : 200≤z) (hi : i∈z.primeFactors)
    (hp : p+1≤2*i) (hu : p≤19) :
    originShortTerm p z i≤a (2*(z-1)) := by
  unfold originShortTerm
  split
  · exact term_mono (by have := (tie_mass_div hi).2;omega)
  have hh : 2*i=p+1 ∨ p+2≤2*i := by omega
  rcases hh with hh|hh
  · have h₁ : 2≤z/i := (Nat.le_div_iff_mul_le (Nat.mem_primeFactors.mp hi).1.pos).mpr (by omega)
    have h₂ := Nat.mul_le_mul_right (z/i) hp
    rw [Nat.succ_mul,Nat.mul_assoc 2,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hi).2.1] at h₂
    exact term_mono (by omega)
  have h₂ := Nat.mul_le_mul_right (z/i) hh
  rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hi).2.1] at h₂
  exact term_mono (by have := (tie_mass_div hi).1;omega)

theorem origin_short_last (hi : i∈z.primeFactors) (hp : p≤ i) :
    originShortTerm p z i≤a (z-1) := by
  unfold originShortTerm
  split
  · exact term_mono (by have := (tie_mass_div hi).2;omega)
  next he =>
    have hh := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hp (Ne.symm he)) (tie_mass_div hi).1
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hi).2.1] at hh
    exact term_mono (by omega)

theorem OriginSept.short_bound (o : OriginSept z q r s t u v w)
    (hp : p≤19) (hq : 11≤q) :
    (∏ i∈z.primeFactors, originShortTerm p z i)≤
      originShortTerm p z q*originShortTerm p z r*originShortTerm p z s*a (z-1)^4 := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have hr := origin_pack_ge13 (origin_pack_primes (joint_orbit_factor o.fr).prime (by omega)) (by omega)
  have hs := origin_pack_ge17 (origin_pack_primes (joint_orbit_factor o.fs).prime (by omega)) (by omega)
  have ht := origin_pack_ge19 (origin_pack_primes (joint_orbit_factor o.ft).prime (by omega)) (by omega)
  rw [o.hset]
  repeat rw [Finset.prod_insert (by simp;omega)]
  rw [Finset.prod_singleton]
  have hh := Nat.mul_le_mul (Nat.mul_le_mul
    (origin_short_last o.ft (by omega : p≤t)) (origin_short_last o.fu (by omega : p≤u)))
    (Nat.mul_le_mul (origin_short_last o.fv (by omega : p≤v)) (origin_short_last o.fw (by omega : p≤w)))
  rw [←Nat.pow_two,←Nat.pow_two,←Nat.pow_mul] at hh
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ hh)

end A211384Rounding
#print axioms A211384Rounding.origin_short_at
#print axioms A211384Rounding.origin_short_last
#print axioms A211384Rounding.OriginSept.short_bound
