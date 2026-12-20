import A211384Track22FiniteGreedyOriginTowerHeight

/-!
# A large valuation survives at both multipliers or persists in a strictly deeper corner
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_stair (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (ht : IsPrime t) (hv : k+b<(cornerRaw p q z i j).factorization t) :
    (t^(b+1)∣multiplier (p*i) ∧ t^(b+1)∣multiplier (q*j)) ∨
    ∃ u v, CornerIndex z u ∧ CornerIndex z v ∧ u∣i ∧ v∣j ∧
      originDepth z i j<originDepth z u v ∧ k<(cornerRaw p q z u v).factorization t := by
  by_cases hh : ∀ u,0<u → u< i → u∣i → (cornerRaw p q z u j).factorization t≤k
  · by_cases he : ∀ v,0<v → v<j → v∣j → (cornerRaw q p z v i).factorization t≤k
    · have h₁ := joint_value_lift hp hq ht hz hi hj hh hv
      rw [origin_raw_exchange] at hv
      have h₂ := joint_value_lift hq hp ht hz hj hi he hv
      exact .inl ⟨((prime_iff.mp ht).pow_dvd_iff_le_factorization
        (mul_pos_of_step (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1)).ne').mpr h₁,
        ((prime_iff.mp ht).pow_dvd_iff_le_factorization
          (mul_pos_of_step (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hj.1)).ne').mpr h₂⟩
    push Not at he
    obtain ⟨v,h₁,h₂,h₃,h₄⟩ := he
    have hv' : CornerIndex z v := ⟨h₁,lt_trans h₂ hj.2.1,Nat.dvd_trans h₃ hj.2.2⟩
    rw [origin_raw_exchange] at h₄
    exact .inr ⟨i,v,hi,hv',Nat.dvd_refl _,h₃,
      Nat.add_lt_add_left (origin_drop hv' hj h₃ h₂.ne) _,h₄⟩
  push Not at hh
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := hh
  have hu : CornerIndex z u := ⟨h₁,lt_trans h₂ hi.2.1,Nat.dvd_trans h₃ hi.2.2⟩
  exact .inr ⟨u,j,hu,hj,h₃,Nat.dvd_refl _,
    Nat.add_lt_add_right (origin_drop hu hi h₃ h₂.ne) _,h₄⟩

end A211384Rounding
#print axioms A211384Rounding.origin_stair
