import A211384Track22OffsetLEndTen

/-!
# Uniform bounds for a binary endpoint paid for by any fixed pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s C : Nat}

theorem AboveTwo.end_odd_bound (hg : AboveTwo) (C k : Nat) :
    ∃ w, ∀ p s x, Prior (2*(p*(s*x))) → 3≤p → ¬2∣p → p+2≤s → s≤k →
      EndCost p s x C → x<w := by
  obtain ⟨u,hu⟩ := hg (C^2) (12*(k+1)+1) (6*(k+1)) (by omega)
    (by omega : 2*(6*(k+1))<12*(k+1)+1)
  refine ⟨8*k+2*u+1,?_⟩
  intro p s x h hp ho hs hk he
  apply Nat.lt_of_not_ge
  intro hx
  obtain ⟨d,y,hd,hy,hc⟩ := he.odd h hp ho hs (by omega)
  have hl := Nat.mul_le_mul_left (k+1) hy
  have hm := Nat.mul_le_mul_left d (by omega : s≤k+1)
  apply Nat.not_le_of_lt (hu d y (by omega) _) hc
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<s)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
  rw [Nat.add_mul (12*s),Nat.one_mul,Nat.mul_add] at hl
  rw [Nat.mul_comm d,Nat.mul_comm d] at hm
  rw [show s*(6*(k+1)*y)=(k+1)*(6*s*y) by ac_rfl,
    show s*(12*(k+1)*d)=(k+1)*(12*s*d) by ac_rfl]
  omega

theorem AboveTwo.end_even_bound (hg : AboveTwo) (C : Nat) :
    ∃ w, ∀ s x, Prior (2*(2*(s*x))) → 3≤s → ¬2∣s → EndCost 2 s x C → x<w := by
  obtain ⟨u,hu⟩ := hg (C^2) 25 12 (by decide) (by decide)
  obtain ⟨v,hv⟩ := hg (C^4) 25 12 (by decide) (by decide)
  refine ⟨3*(u+v)+201,?_⟩
  intro s x h hs ho he
  apply Nat.lt_of_not_ge
  intro hx
  by_cases hi : s=5
  · subst s
    obtain ⟨d,y,hd,hy,hc⟩ := he.ten h (by omega)
    exact Nat.not_le_of_lt (hv d y (by omega) hy) hc
  have hh : ∃ d y, x≤3*d ∧ 25*d≤12*y ∧ a y≤C^2*a d := by
    by_cases hj : s=3
    · subst s
      exact he.six h (by omega)
    exact he.even h (by omega) ho (by omega)
  obtain ⟨d,y,hd,hy,hc⟩ := hh
  exact Nat.not_le_of_lt (hu d y (by omega) hy) hc

theorem AboveTwo.end_pair_bound (hg : AboveTwo) (C k : Nat) :
    ∃ w, ∀ p s x, Prior (2*(p*(s*x))) → IsPrime p → IsPrime s → p<s → s≤k →
      EndCost p s x C → x<w := by
  obtain ⟨u,hu⟩ := hg.end_odd_bound C k
  obtain ⟨v,hv⟩ := hg.end_even_bound C
  refine ⟨u+v,?_⟩
  intro p s x h hp hs hl hk he
  have hi := hp.large
  have ho := odd_prime_not_even hs (by omega)
  by_cases hj : p=2
  · subst p
    have := hv s x h (by omega) ho he
    omega
  have ho' := odd_prime_not_even hp (by omega)
  have := hu p s x h (by omega) ho' (by omega) hk he
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.end_odd_bound
#print axioms A211384Rounding.AboveTwo.end_even_bound
#print axioms A211384Rounding.AboveTwo.end_pair_bound
