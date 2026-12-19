import A211384Track22JointSpacing

/-!
# Finiteness at bounded bases having two odd divisors within a factor of two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem TripleGrowth.joint_family (hg : TripleGrowth) (k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → z≤k → ¬JointSparse z → p*q*z<w := by
  obtain ⟨u,hu⟩ := hg.peak_finite k
  obtain ⟨t,ht⟩ := hg.joint_sparse (a (2*k))
  refine ⟨u+2*t*k+1,?_⟩
  have aux (p q z) (h : Peak p q z) (hp : p≤q) (hz : z≤k) (hs : ¬JointSparse z) :
      p*q*z<u+2*t*k+1 := by
    by_cases hl : p*q*z<u
    · omega
    obtain ⟨rfl,_,hb⟩ := hu _ _ _ h hp hz (by omega)
    have hh : q<t := Nat.lt_of_not_ge fun hh => hs (ht _ _ h hb hh)
    have := Nat.mul_le_mul (by omega : 2*q≤2*t) hz
    omega
  intro p q z h hz hs
  rcases Nat.le_total p q with he|he
  · exact aux _ _ _ h he hz hs
  rw [Nat.mul_comm p q]
  exact aux _ _ _ h.symm he hz hs

theorem joint_nonsparse (hd : 15∣z) : ¬JointSparse z := by
  intro he
  have := he 3 5 (Nat.dvd_trans (by decide : 3∣15) hd)
    (Nat.dvd_trans (by decide : 5∣15) hd) (by decide) (by decide) (by decide)
  omega

theorem TripleGrowth.joint_fifteen (hg : TripleGrowth) (k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → z≤k → 15∣z → p*q*z<w := by
  obtain ⟨w,hw⟩ := hg.joint_family k
  exact ⟨w,fun _ _ _ h hz hd => hw _ _ _ h hz (joint_nonsparse hd)⟩

end A211384Rounding
#print axioms A211384Rounding.TripleGrowth.joint_family
#print axioms A211384Rounding.joint_nonsparse
#print axioms A211384Rounding.TripleGrowth.joint_fifteen
