import A211384Track22StepSixSmall

/-!
# A sharp modulus estimate at a first low doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem shortSix.even_bound (h : shortSix (2*v)) (hl : 243≤2*v) :
    modulus (2*v)≤4*a v := by
  let b := if 8∣v then 4 else if 2∣v ∧ ¬4∣v then 2 else 3
  have hp : 0<b ∧ b≤4 := by unfold b; split <;> first | decide | split <;> decide
  have hh : K 2 v ∣ b := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨r,x,hr,ho,he,hd⟩ := factor_missing twoPrime (by omega) hn
    have hi := odd_prime_not_even hr (by have := hr.large; omega)
    have hx := (h.unique hl hr ho (by rw [he,Nat.mul_left_comm] : 2*v=r*(2*x)))
    have hg : x=1 ∨ x=2 ∨ x=4 ∨ x=8 := by omega
    apply hd
    apply Nat.dvd_trans (residual_dvd ..)
    rcases hg with rfl|rfl|rfl|rfl
    · rw [show Q 2 1=3 by decide,show b=3 by unfold b;rw [if_neg (by omega)];split <;> omega];decide
    · rw [show Q 2 2=2 by decide,show b=2 by unfold b;rw [if_neg (by omega)];split <;> omega];decide
    · rw [show Q 2 4=3 by decide,show b=3 by unfold b;rw [if_neg (by omega)];split <;> omega];decide
    · rw [show Q 2 8=4 by decide,show b=4 from if_pos (by omega)];decide
  rw [←pitch (by decide : 1<2) (by omega : 0<v)]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_dvd hp.1 hh) hp.2)

theorem shortSix.odd_bound (h : shortSix x) (hl : 243≤x) (ho : ¬2∣x) :
    modulus x≤1 := by
  apply Nat.le_of_dvd (by decide : 0<1)
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,y,hr,he,hd⟩ := missing_modulus hn
  have hh := (h.unique hl hr (by intro ht; subst r; exact ho ⟨y,he⟩) he)
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · exact hd (by decide)
  all_goals omega

end A211384Rounding
#print axioms A211384Rounding.shortSix.even_bound
#print axioms A211384Rounding.shortSix.odd_bound
