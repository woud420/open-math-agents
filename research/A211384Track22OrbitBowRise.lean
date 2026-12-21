import A211384Track22OrbitBowHalfLift

/-!
# A rising complementary quotient requires a large earlier greedy modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_rise {H F E K W g : Nat}
    (hf : F < E) (hk : 1 < K) (hg : E=F+g)
    (he : (m+H)*(K*F+1)=m*(W*E)+1) (hw : K < W) :
    E ≤ (m+H)*(K*g-1)+1 ∧ m*(W-K) < H*K ∧
    E ≤ (H*K+H-1)*(K*g-1)+1 := by
  obtain ⟨r,hr,h₁,h₂⟩ := orbit_bow_half_lift hf hk hg he
  have ht := Nat.le_mul_of_pos_left E hr
  have hu : m*(W-K) < H*K := by
    rw [Nat.add_mul] at h₁
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left m (Nat.le_of_lt hw)
    omega
  have hv := Nat.le_mul_of_pos_right m (Nat.sub_pos_of_lt hw)
  have h₃ := Nat.mul_le_mul_right (K*g-1) (by omega : m+H ≤ H*K+H-1)
  exact ⟨by omega,hu,by omega⟩

theorem orbit_bow_fall {H F E K W g : Nat}
    (hg : E=F+g) (hm : 0 < m)
    (he : (m+H)*(K*F+1)=m*(W*E)+1) (hw : W < K) (hh : 0 < H) :
    F < W*g := by
  have hv := Nat.mul_le_mul_right F hw
  rw [Nat.succ_mul] at hv
  have h₀ := Nat.le_mul_of_pos_left (K*F+1) hh
  have h₁ := Nat.mul_le_mul_left m hv
  rw [Nat.mul_add] at h₁
  rw [Nat.add_mul,hg,Nat.mul_add W,Nat.mul_add m (W*F)] at he
  rw [Nat.mul_succ m] at he
  exact Nat.lt_of_mul_lt_mul_left (by omega : m*F < m*(W*g))

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_rise
#print axioms A211384Rounding.orbit_bow_fall
