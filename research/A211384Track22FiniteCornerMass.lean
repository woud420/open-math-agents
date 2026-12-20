import A211384Track22FiniteCornerCut
import A211384Track22FiniteTieTotientGlobal

/-!
# Totient weights on pairs of proper divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerMass (z : Nat) := (z-z.totient)^2

theorem corner_mass_eq (hz : 0<z) :
    (∑ u∈cornerPairs z,u.1.totient*u.2.totient)=cornerMass z := by
  have hh := Nat.sum_totient z
  rw [←Nat.cons_self_properDivisors hz.ne',Finset.sum_cons] at hh
  have he : (∑ i∈z.properDivisors,i.totient)=z-z.totient := by omega
  rw [cornerPairs,Finset.sum_product]
  simp only [←Finset.mul_sum,←Finset.sum_mul,he,cornerMass,pow_two]

theorem corner_mass_count (hz : 1<z) (f : CornerWeight)
    (ht : c<∏ u∈cornerPairs z,f u) :
    ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧ c^(i.totient*j.totient)<f (i,j)^cornerMass z := by
  by_contra! hl
  have hs : (∏ u∈cornerPairs z,f u)^cornerMass z ≤ c^cornerMass z := by
    conv => rhs; rw [←corner_mass_eq (Nat.zero_lt_of_lt hz)]
    rw [←Finset.prod_pow,←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod'
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := (corner_pairs_iff (Nat.zero_lt_of_lt hz)).mp hij
    exact hl i j hi hj
  have hx := tie_totient_strict hz
  exact Nat.not_lt_of_ge hs (Nat.pow_lt_pow_left ht (by
    exact (Nat.pow_pos (show 0<z-z.totient by omega)).ne'))

end A211384Rounding
#print axioms A211384Rounding.corner_mass_eq
#print axioms A211384Rounding.corner_mass_count
