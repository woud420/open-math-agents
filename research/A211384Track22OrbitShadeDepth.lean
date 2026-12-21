import A211384Track22OrbitShadeStep

/-!
# Choosing the repetition depth from the base size
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_shade_depth (hb : 5≤ i) (hk : 2≤k) (ha : m<i-3) :
    m*k+1+k<(i-2)*k ∧ k≤(i-2)*k-(m*k+k) ∧
    i-4+k≤m+((i-2)*k-(m*k+k)) := by
  have h₀ := Nat.mul_le_mul_right k (show m+2≤ i-2 by omega)
  have h₂ := Nat.le_mul_of_pos_right (i-2-(m+2)) (show 0<k by omega)
  rw [Nat.sub_mul,Nat.add_mul,Nat.two_mul] at h₂
  rw [Nat.add_mul,Nat.two_mul] at h₀
  omega

theorem orbit_shade_cutoff (hd : 0<d) (he : d≤q) (hk : 2≤k)
    (hv : y<q^(k*(k-1))) : y<(q^k/d+1)^k := by
  have ht : q^(k-1)≤q^k/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    apply Nat.le_trans (Nat.mul_le_mul_left _ he)
    rw [←Nat.pow_succ,show (k-1).succ=k by omega]
    exact Nat.le_refl _
  rw [Nat.mul_comm k,Nat.pow_mul] at hv
  exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_left (by omega) _)

end A211384Rounding
#print axioms A211384Rounding.orbit_shade_depth
#print axioms A211384Rounding.orbit_shade_cutoff
