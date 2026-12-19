import A211384Track22LevelPredecessor

/-!
# A strict earlier quotient witness at a prime deletion or the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.level_alternative (h : Peak p q z) (ho : p≠2 ∨ ¬2∣z) :
    (Q p (q*z-1)<Q p z ∧ lossDiv p q z∣multiplier (q*z)) ∨
    ∃ r x, IsPrime r ∧ r≠q ∧ z=r*x ∧ 0<x ∧ Q p (q*x)<Q p z := by
  by_cases he : PrevCharge p q z 1
  · have hq := h.pair.right.large
    have hp := h.pair.left.large
    have hz := h.base
    have hh := he.payment hp h.pair.right hz
    rw [Nat.one_mul] at hh
    refine .inl ⟨h.charge_prev he,?_⟩
    rw [need_greedy (by omega) (by omega) (by omega)]
    exact Nat.dvd_trans (residual_dvd ..) hh
  right
  apply Classical.byContradiction
  intro hn
  apply he
  intro r x hr hh hx
  have hz := h.base
  have hx' := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have ho' : p≠2 ∨ r≠2 := ho.imp_right (fun hf h₂=>hf (by rw [hx,h₂];exact Nat.dvd_mul_right ..))
  have hl : Q p z≤Q p (q*x) :=
    Nat.le_of_not_lt fun ht=>hn ⟨r,x,hr,hh,hx,hx',ht⟩
  subst z
  rw [Nat.one_mul,Nat.le_antisymm hl (h.exchange hr ho' hx')]
  exact Nat.dvd_refl _

theorem Peak.level_prior (h : Peak p q z) (ho : p≠2 ∨ ¬2∣z) :
    ∃ y, q≤y ∧ y<q*z ∧ Q p y<Q p z ∧ (¬IsPrime z → 2*q≤y) ∧
      (y=q*z-1 ∨ (y∣q*z ∧ 2*y≤q*z)) := by
  have hq := h.pair.right.large
  have hz := h.base
  rcases h.level_alternative ho with ⟨hl,_⟩|⟨r,x,hr,_,he,hx,hl⟩
  · have := Nat.mul_le_mul_right q (by omega : 2≤z)
    rw [Nat.mul_comm z q] at this
    refine ⟨q*z-1,by omega,by omega,hl,?_,.inl rfl⟩
    intro hc
    have hi := Nat.mul_le_mul_right q (by
      have : z≠2 := fun he=>hc (by rw [he];exact twoPrime)
      omega : 3≤z)
    rw [Nat.mul_comm z q] at hi
    omega
  have hh : q*z=r*(q*x) := by rw [he,Nat.mul_left_comm]
  refine ⟨q*x,Nat.le_mul_of_pos_right _ hx,(by rw [hh];exact lt_index hr.large (Nat.mul_pos (by omega) hx)),hl,?_,.inr ⟨⟨r,hh.trans (Nat.mul_comm ..)⟩,?_⟩⟩
  · intro hc
    have hi : x≠1 := by
      intro hi
      rw [hi,Nat.mul_one] at he
      exact hc (by rwa [he])
    rw [Nat.mul_comm q x]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [hh]
  exact Nat.mul_le_mul_right _ hr.large

end A211384Rounding
#print axioms A211384Rounding.Peak.level_alternative
#print axioms A211384Rounding.Peak.level_prior
