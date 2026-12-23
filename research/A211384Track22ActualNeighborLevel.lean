import A211384Track22ActualNeighborBudget

/-!
# Locating the cost of every recovered level with no short interval assumption
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem prefix_cost (h : Peak p q z) (hx : 2 ≤ x) (hy : x+2*z ≤ q*z)
    (hl : Q p x ≤ b) (hb : b < Q p z) (he : ¬ Earlier (p*q*z)) :
    ∃ w, 0 < w ∧ w < 2*z ∧
      a (p*(x+w-1)) < (b+1)*a x ∧ (b+1)*a x ≤ a (p*(x+w)) ∧
      (a x ≤ b*accumulated modulus x w ∨
       (b+1)*accumulated (fee (p*q*z)) x w <
         accumulated modulus (p*(x+w-1)) p) := by
  obtain ⟨w,hw,hw',ha,hc⟩ := prefix_crossing h hx hy hl hb
  refine ⟨w,hw,hw',ha,hc,?_⟩
  rcases prefix_alternative hx he hc with ht|ht
  · exact .inl ht
  have hp := h.pair.left.large
  have hg := prefix_greedy (show 2 ≤ p*(x+w-1) from le_trans (by omega : 2 ≤ p)
    (Nat.le_mul_of_pos_right _ (by omega))) p
  rw [show p*(x+w-1)+p=p*(x+w) by
    rw [←Nat.mul_succ];congr 1;omega] at hg
  rw [Nat.mul_add] at ht
  exact .inr (by omega)

theorem prefix_level_descent (h : Peak p q z) (hx : 2 ≤ x) (hy : x+2*z ≤ q*z)
    (hl : Q p x ≤ b) (hb : b < Q p z)
    (ha : a (p*(x+w-1)) < (b+1)*a x) (hc : (b+1)*a x ≤ a (p*(x+w)))
    (hm : b*accumulated modulus x w < a x)
    (ht : accumulated modulus (p*(x+w-1)) p ≤ (b+1)*accumulated (fee (p*q*z)) x w) :
    Earlier (p*q*z) := by
  by_contra he
  obtain ⟨k,_,_,h₁,h₂,h₃⟩ := prefix_cost h hx hy hl hb he
  have hk := locate_upper ha hc h₁ h₂
  rw [show k=w by omega] at h₃
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prefix_cost
#print axioms A211384Rounding.LastFall.prefix_level_descent
