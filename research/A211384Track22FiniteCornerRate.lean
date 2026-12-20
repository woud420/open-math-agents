import A211384Track22FiniteCornerMass

/-!
# A linear cost in each of two complementary divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerCost (r z i j : Nat) := (r-1)^2*(z/i)*(z/j)

theorem corner_cost (hz : 0<z) (hi : i∣z) (hj : j∣z) (hr : z≤r*z.totient) :
    cornerMass z≤cornerCost r z i j*(i.totient*j.totient) := by
  have hh : z-z.totient≤(r-1)*z.totient := by
    rw [Nat.sub_mul,one_mul]
    exact Nat.sub_le_sub_right hr _
  have hu := Nat.mul_le_mul (tie_totient_compare hz hi) (tie_totient_compare hz hj)
  apply Nat.le_trans (Nat.pow_le_pow_left hh 2)
  rw [Nat.mul_pow,sq z.totient]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hu)
  unfold cornerCost
  exact Nat.le_of_eq (by ring)

theorem corner_cost_surplus (hz : 1<z) (f : CornerWeight) (hr : z≤r*z.totient)
    (ht : c<∏ u∈cornerPairs z,f u) :
    ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧ c<f (i,j)^cornerCost r z i j := by
  obtain ⟨i,j,hi,hj,hl⟩ := corner_mass_count hz f ht
  have he : 0<f (i,j) := by
    by_contra! hn
    have hm : 0<cornerMass z := Nat.pow_pos (Nat.sub_pos_of_lt (tie_totient_strict hz)) (n:=2)
    rw [show f (i,j)=0 by omega,Nat.zero_pow hm] at hl
    omega
  have hg := corner_cost (by omega : 0<z) hi.2.2 hj.2.2 hr
  have hu := Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right he hg)
  rw [Nat.pow_mul (f (i,j))] at hu
  exact ⟨i,j,hi,hj,Nat.lt_of_not_ge (fun h=>Nat.not_lt_of_ge (Nat.pow_le_pow_left h _) hu)⟩

end A211384Rounding
#print axioms A211384Rounding.corner_cost
#print axioms A211384Rounding.corner_cost_surplus
