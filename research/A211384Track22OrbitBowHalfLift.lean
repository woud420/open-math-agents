import A211384Track22OrbitBowCenter

/-!
# The integer defect at a pair of earlier divisors cannot vanish
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_half_lift {H F E K W g : Nat}
    (hf : F < E) (hk : 1 < K)
    (hg : E=F+g) (he : (m+H)*(K*F+1)=m*(W*E)+1) :
    ∃ r, 0 < r ∧ (m+H)*K=m*W+r ∧ r*E=(m+H)*(K*g-1)+1 := by
  have ht := Nat.le_mul_of_pos_right K (by omega : 0 < g)
  have h₁ := Nat.mul_le_mul_left (m+H) (by omega : 1 ≤ K*g)
  rw [Nat.mul_one] at h₁
  have h₂ : (m+H)*K*E=m*W*E+((m+H)*(K*g-1)+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←Nat.mul_assoc m W] at he
    rw [Nat.mul_sub,Nat.mul_one,←Nat.mul_assoc (m+H) K,hg,Nat.mul_add,Nat.mul_add (m*W)]
    rw [hg,Nat.mul_add (m*W)] at he
    rw [←Nat.mul_assoc (m+H) K] at h₁
    omega
  have h₃ := Nat.lt_of_mul_lt_mul_right (by omega : m*W*E < (m+H)*K*E)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h₃)
  rw [hr,Nat.add_mul] at h₂
  exact ⟨r,by omega,hr,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_half_lift
