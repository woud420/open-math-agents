import A211384Track22OrbitBowFlat

/-!
# An inverse of one forces a divisor of the half-index term or a large modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_equal {H F E K W g : Nat}
    (hf : F < E) (hk : 1 < K) (hg : E=F+g) (hm : 0 < m) (hh : 0 < H)
    (he : (m+H)*(K*F+1)=m*(W*E)+1)
    (ht : (H*K+H-1)*(K*g-1)+1 < E) :
    K=W ∧ ∃ r, 0 < r ∧ m+H=r*K+1 ∧ m*g=H*F+r ∧
      r*(K*g-1)=H*F+(H-1)*g := by
  have hv : K=W := by
    rcases Nat.lt_trichotomy K W with h|h|h
    · have := (orbit_bow_rise hf hk hg he h).2.2
      omega
    · exact h
    have ha := orbit_bow_fall hg hm he h hh
    have hb := Nat.mul_le_mul_right g h
    rw [Nat.succ_mul] at hb
    have hc := Nat.le_mul_of_pos_left K hh
    have hd := Nat.le_mul_of_pos_left (K*g-1) (by omega : 0 < H*K+H-1)
    omega
  rw [←hv] at he
  exact ⟨hv,orbit_bow_flat hf hm hh hk hg he⟩

theorem orbit_bow_small {F E K W g : Nat}
    (hf : F < E) (hk : 1 < K) (hg : E=F+g) (hm : 0 < m)
    (he : (m+1)*(K*F+1)=m*(W*E)+1)
    (ht : K*(K*g-1)+1 < E) :
    K=W ∧ K*g-1 ∣ F ∧ K ∣ m := by
  obtain ⟨ha,r,_,hr,_,hs⟩ := orbit_bow_equal hf hk hg hm (by decide : 0 < 1) he
    (by rw [Nat.one_mul,Nat.add_sub_cancel];exact ht)
  rw [Nat.one_mul,Nat.sub_self,Nat.zero_mul,Nat.add_zero] at hs
  exact ⟨ha,⟨r,by rw [Nat.mul_comm,hs]⟩,⟨r,by rw [Nat.mul_comm];omega⟩⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_equal
#print axioms A211384Rounding.orbit_bow_small
