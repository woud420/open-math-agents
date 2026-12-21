import A211384Track22OrbitBowRise

/-!
# Equal complementary quotients force a small divisor at the earlier increment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_flat {H F E K g : Nat}
    (hf : F < E) (hm : 0 < m) (ht : 0 < H) (hk : 1 < K) (hg : E=F+g)
    (he : (m+H)*(K*F+1)=m*(K*E)+1) :
    ∃ r, 0 < r ∧ m+H=r*K+1 ∧ m*g=H*F+r ∧
      r*(K*g-1)=H*F+(H-1)*g := by
  obtain ⟨r,hr,h₁,h₂⟩ := orbit_bow_half_lift hf hk hg he
  rw [Nat.add_mul] at h₁
  have hu : r=H*K := by omega
  rw [hu,Nat.mul_assoc H,hg,Nat.mul_add K,Nat.mul_add H,
    Nat.mul_sub,Nat.mul_one,Nat.add_mul] at h₂
  have hh := Nat.le_mul_of_pos_right K (by omega : 0 < g)
  have h₃ := Nat.mul_le_mul_left (m+H) (by omega : 1 ≤ K*g)
  rw [Nat.mul_one,Nat.add_mul] at h₃
  have h₄ : m*(K*g)=H*(K*F)+(m+H-1) := by omega
  rw [Nat.mul_left_comm m,Nat.mul_left_comm H] at h₄
  have hv : H*F ≤ m*g := Nat.le_of_mul_le_mul_left (by omega : K*(H*F) ≤ K*(m*g)) (by omega)
  obtain ⟨u,hu'⟩ := Nat.exists_eq_add_of_le hv
  rw [hu',Nat.mul_add,Nat.mul_comm K u] at h₄
  have hi : 0 < u := by
    by_cases hu'' : u=0
    · rw [hu'',Nat.zero_mul] at h₄;omega
    omega
  refine ⟨u,hi,by omega,hu',?_⟩
  have hw := congrArg (fun x => x*g) (by omega : m+H=u*K+1)
  change (m+H)*g=(u*K+1)*g at hw
  rw [Nat.add_mul,Nat.succ_mul,hu',Nat.mul_assoc] at hw
  have := Nat.le_mul_of_pos_left g (by omega : 0 < H)
  rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_flat
