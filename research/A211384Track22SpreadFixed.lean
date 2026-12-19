import A211384Track22SpreadDoubleOdd

/-!
# Reducing all odd jump bounds to a single residue class
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def StopsOne (b : Nat) := ∃ c t, ∀ n, Prior n → NoOneRise n b t c

theorem StopsOne.large (hs : StopsOne b) :
    ∃ c t, 2≤c ∧ ∀ n, Prior n → NoOneRise n b t c := by
  obtain ⟨c,t,ht⟩ := hs
  refine ⟨c+2,t,by omega,?_⟩
  intro n h y hy hn ho hr hl hm hj
  exact ht n h y hy hn ho hr hl hm (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hj)

theorem AboveTwo.one_to_odd (hg : AboveTwo) (hs : ∀ b, StopsOne b) (b : Nat) :
    ∃ c t, OffsetOddStop b c t := by
  obtain ⟨C,t,hC,ht⟩ := (hs b).large
  obtain ⟨D,u,hD,hu⟩ := (hs (C*b)).large
  obtain ⟨v,hv⟩ := hg.double_odd_rule b (t+u) C D hC hD
  obtain ⟨w,hw⟩ := hg.odd_small b 1
  refine ⟨C,t+u+v+w+3,?_⟩
  intro n x h hx hn ho hl hm hj
  have h₁ : NoOneRise n b (t+u) C :=
    fun y hy=>ht n h y (by omega)
  have h₂ : NoOneRise n (C*b) (t+u) D :=
    fun y hy=>hu n h y (by omega)
  have h₃ := hv n x h₁ h₂ ⟨h,⟨by omega,hn,hl⟩,ho⟩ (by omega)
  by_cases hd : 3∣x
  · have := hw n x h (by omega) hn ho (.inl hd) hl
    omega
  exact h₁ x (by omega) hn ho (by omega) hl hm hj

end A211384Rounding
#print axioms A211384Rounding.StopsOne.large
#print axioms A211384Rounding.AboveTwo.one_to_odd
