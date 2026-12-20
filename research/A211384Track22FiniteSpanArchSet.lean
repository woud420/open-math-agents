import A211384Track22FiniteSpanArchPeakTail

/-!
# Odd divisors between three halves of a prime and twice that prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B D : Nat}

def spanArchSet (z p : Nat) :=
  (Finset.range (2*p)).filter (fun d=>3*(p+1)≤2*d ∧ ¬2∣d ∧ d∣z)

theorem span_arch_set (hp : IsPrime p) (hp' : 2<p) (hd : p∣z)
    (he : d∈spanArchSet z p) :
    SpanOddDiv z d ∧ SpanOddDiv z (p*d) ∧ p*d≤2*p^2 ∧ 3*(p+1)≤2*d ∧ d<2*p := by
  obtain ⟨hl,hu,ho,hz⟩ := Finset.mem_filter.mp he
  rw [Finset.mem_range] at hl
  have ht := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have hf := odd_prime_not_even hp hp'
  have hh : ¬p∣d := by
    intro ha
    obtain ⟨b,hb⟩ := ha
    have h₀ : 1<b := by
      apply Nat.lt_of_mul_lt_mul_left (a:=p)
      rw [Nat.mul_one,←hb]
      omega
    have h₁ := Nat.mul_le_mul_left p h₀
    rw [←hb,Nat.mul_comm p 2] at h₁
    omega
  have h₂ := (hp.coprime_of_not_dvd hh).mul_dvd_of_dvd_of_dvd hd hz
  have h₃ := Nat.mul_le_mul_left p hl.le
  rw [Nat.mul_left_comm p 2,←Nat.pow_two] at h₃
  exact ⟨⟨by omega,ho,hz⟩,⟨by omega,fun he=>(Nat.prime_two.dvd_mul.mp he).elim hf ho,h₂⟩,h₃,hu,hl⟩

theorem span_arch_arith (hl : 3*(p+1)≤2*r) (hu : s<2*p) (hr : r<s) :
    5*s≤7*r ∧ s≤2*p ∧ 3*p*(p*s+r)≤2*r*(p*s) := by
  have h₁ := Nat.mul_le_mul_left (3*p) (Nat.add_le_add_left hr.le (p*s))
  rw [←Nat.succ_mul] at h₁
  refine ⟨by omega,by omega,Nat.le_trans h₁ ?_⟩
  exact Nat.le_trans (Nat.le_of_eq (by rw [Nat.succ_eq_add_one];ac_rfl)) (Nat.mul_le_mul_right (p*s) hl)

end A211384Rounding
#print axioms A211384Rounding.span_arch_set
#print axioms A211384Rounding.span_arch_arith
