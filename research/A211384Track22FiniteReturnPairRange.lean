import A211384Track22FiniteReturnTwoRise

/-!
# The first active deletion at a high-slot odd multiplier must be below twice that multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_pair_range (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : ReturnRough p z 1)
    (hi : 3≤p) (hd : s∣Q p z) (ht : s.primeFactors.card≤2)
    (hb : Q p z≤6*s) :
    ∃ r∈z.primeFactors, ∃ t∈z.primeFactors,
      p<r ∧ r<t ∧ ¬ReturnEdge p r t ∧ r<2*p ∧ s≤Q p (z/r)*Q p (z/t) := by
  have hn := Nat.le_mul_of_pos_left z
    (Nat.mul_pos (by omega : 0<p) (Nat.zero_lt_of_lt h.pair.right.large))
  have hb' := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hb'
  have hh' := lt_of_lt_of_le hb' (le_trans (h.interp_half (by omega) hi)
    (Nat.mul_le_mul (Nat.le_trans h.loss.le hb) (term_mono (by omega : (z+1)/2≤z-1))))
  rw [Nat.pow_two] at hh'
  obtain ⟨r,hr,t,ht',hr',hlt,he,h₁⟩ := h.return_pay_pair hz hc hs hf hp hd ht
    (Nat.lt_of_mul_lt_mul_right hh')
  refine ⟨r,hr,t,ht',hr',hlt,he,?_,h₁⟩
  have hu := prime_iff.mpr (Nat.mem_primeFactors.mp hr).1
  have hv := prime_iff.mpr (Nat.mem_primeFactors.mp ht').1
  have ho := odd_prime_not_even hu (by omega)
  by_cases h₄ : p=3
  · subst p
    have := return_edge_three hu hv hr' hlt he
    omega
  by_contra! h₅
  have := odd_prime_not_even h.pair.left hi
  obtain ⟨h₂,h₃⟩ := h.before.return_double_rise h.pair.left (by omega)
    hr ht' (by omega) hlt hn
  have hw := h.return_six_cut hz hc hs hf ht'
  apply Nat.not_lt_of_ge _ hb'
  exact le_trans (h.return_interp hi (by omega)) (le_trans
    (Nat.mul_le_mul_right _ (le_trans h.loss.le (le_trans hb (Nat.mul_le_mul_left _ h₁))))
    (le_trans (le_of_eq (by ac_rfl : 6*(Q p (z/r)*Q p (z/t))*a (z/(p-1)+1)=
      Q p (z/r)*Q p (z/t)*a (z/(p-1)+1)*6)) (le_trans (Nat.mul_le_mul_left _ hw) h₃)))

theorem Peak.return_range_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p q z+1))
    (hp : ReturnRough p z 1) (hi : 3≤p) (hd : s∣Q p z) (ht : s.primeFactors.card≤2)
    (hb : Q p z≤6*s) (he : ∀ r∈z.primeFactors,p<r → 2*p≤r) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,hr,_,_,hr',_,_,hl,_⟩ := h.return_pair_range hz hc hs hf hh hp hi hd ht hb
  exact Nat.not_lt_of_ge (he r hr hr') hl

end A211384Rounding
#print axioms A211384Rounding.Peak.return_pair_range
#print axioms A211384Rounding.Peak.return_range_descent
