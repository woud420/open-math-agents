import A211384Track22FiniteCofaceForwardEvenFee

/-!
# Eight primes at a large modulus throughout the short interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.forward_modulus (h : Prior n) (hw : w<n) (hs : SmallFour d)
    (hd : 3*d≤4*w) (hc : d.primeFactors.card≤7) (hi : 1<d) :
    modulus d*a (Nat.sqrt d)≤a w^4 := by
  obtain ⟨p,x,rfl,ht⟩ := tie_least_exists hi
  have hx := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  obtain ⟨l,ho,he⟩ := span_removals (p:=p) hx
  obtain ⟨hv,hu⟩ := forward_base_fee ht.1 hx ho he
  have hl : ∀ i∈l, Removed p x i := fun _ hi=>(he _).mp hi
  have ha : l.length≤6 := by omega
  have hp := ht.1.large
  apply le_trans (Nat.mul_le_mul_right _ hv)
  apply Nat.le_of_not_lt
  intro hh
  have hh' := Nat.pow_lt_pow_left hh (by decide : (2:Nat)≠0)
  rw [Nat.mul_pow,←Nat.pow_mul] at hh'
  apply Nat.not_le_of_lt hh'
  by_cases hp' : p=2
  · subst p
    exact h.forward_even_fee hw ht hs hx hd hl ho ha
  have hr := positive (Nat.le_sqrt.mpr (by omega) : 0<Nat.sqrt (p*x))
  exact le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hr (by decide : 2≤5)))
    (h.forward_odd_fee hw ht hs (small_four_not_prime ht.1 hx hs).1 (by omega) hd hl ho ha)

theorem Prior.forward_eight (h : Prior n) (hw : 3000≤w) (hn : 2*w+420<n)
    (hd : w<d) (hu : 3*d≤4*w)
    (he : a w^4<a (Nat.sqrt d)*modulus d) :
    8≤d.primeFactors.card := by
  have ht : Nat.sqrt d≤w := by
    have := Nat.sqrt_le d
    by_contra! hh
    have := Nat.mul_le_mul (by omega : 2≤Nat.sqrt d) hh.le
    omega
  have h₁ : a w^3<8*d*modulus d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a w)
    rw [←Nat.pow_succ]
    refine lt_of_lt_of_le he ?_
    rw [Nat.mul_right_comm (8*d)]
    exact Nat.mul_le_mul_right _ (le_trans (term_mono ht)
      (Nat.le_mul_of_pos_left _ (by omega)))
  have hs := h.half_three hw hn hd (by omega) h₁
  by_contra! hc
  rw [Nat.mul_comm] at he
  exact Nat.not_le_of_lt he (h.forward_modulus (by omega) hs hu (by omega) (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.forward_modulus
#print axioms A211384Rounding.Prior.forward_eight
