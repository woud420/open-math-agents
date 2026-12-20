import A211384Track22FiniteReturnTwoScale

/-!
# Two large prime deletions cannot fund the full interpolated square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_double_rise (h : Prior n) (hp : IsPrime p) (h₁ : 5≤p)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) (hl : 2*p<r) (ht : r<s)
    (hn : z≤n) :
    4*(p*p)≤z ∧ Q p (z/r)*Q p (z/s)*a (z/(p-1)+1)*a (z/s)≤a (z-1)^2 := by
  obtain ⟨hr',hr₀,hz⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hs',hs₀,_⟩ := Nat.mem_primeFactors.mp hs
  have hi : r*s∣z := (Nat.coprime_primes hr' hs').mpr ht.ne |>.mul_dvd_of_dvd_of_dvd hr₀ hs₀
  have hz' := Nat.pos_of_ne_zero hz
  have hw := Nat.le_of_dvd hz' hi
  have hy := Nat.mul_div_cancel' hr₀
  have hv : 1<z/r := (Nat.lt_div_iff_mul_lt' hr₀ 1).mpr (by
    have := Nat.mul_le_mul_left r (show 2≤s by omega)
    omega)
  have hh : 4*(p*p)≤z := by
    rw [show 4*(p*p)=2*p*(2*p) by ring]
    exact le_trans (Nat.mul_le_mul hl.le (by omega)) hw
  have h₀ := odd_prime_not_even (prime_iff.mpr hs') (by omega)
  obtain ⟨ha,hb,hc,hd⟩ := return_scale_indices h₁ hh (by omega : 2*p+3≤s)
  have ho : ¬2∣p := odd_prime_not_even hp (by omega)
  have he : ¬2∣(p-2) := by omega
  obtain ⟨u,hu,hu',hu''⟩ := return_double_coeff h₁ hl (prime_iff.mpr hr') hz' hy
  have hg := Nat.mul_lt_mul_of_pos_right hu' (tie_mass_div hr).1
  rw [hy,Nat.mul_assoc] at hg
  have hx := h.origin_join (by omega) hv hu (.inl ho) hu'' (by omega : p*(u*(z/r))≤z-1)
    (by omega)
  have hy' := h.product (by decide : 0<2) (by omega : 0<p-2) ha (.inr he) (lt_of_lt_of_le hc hn)
  have hj := le_trans (Nat.mul_le_mul (term_mono hb) (term_mono hd))
    (le_trans hy' (Nat.mul_le_mul_right _ (term_mono (Nat.le_sub_one_of_lt hc))))
  refine ⟨hh,?_⟩
  rw [Nat.mul_right_comm (Q p ..*_) (a ..),Nat.mul_assoc (Q p ..) (Q p ..),quot,Nat.mul_assoc]
  rw [Nat.pow_two]
  exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.le_of_eq (Nat.mul_comm ..)) hj))
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hx)

end A211384Rounding
#print axioms A211384Rounding.Prior.return_double_rise
