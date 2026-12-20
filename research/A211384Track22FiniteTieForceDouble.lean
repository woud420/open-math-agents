import A211384Track22FiniteTieForcePaid

/-!
# Bounding the square of the quotient at each retained deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_least_remainder (hp : IsPrime p) (hr : r∈x.primeFactors)
    (hs : SmallFour (p*x)) (hx : 0<x) :
    1<x/tieHalf x r := by
  have ht := tie_half_bounds hr
  have hv := Nat.mem_primeFactors.mp hr
  have hu := Nat.le_of_dvd hx ht.2.1
  have hh := Nat.div_pos hu (Nat.lt_of_lt_of_le hv.1.pos ht.1)
  obtain ⟨a,b,c,d,ha,hb,hc,_,h₁,h₂,_⟩ := hs
  have hs : ∃ s, Factor (p*x) s ∧ s≠p ∧ s≠r := by
    by_cases h₃ : a≠p ∧ a≠r
    · exact ⟨a,ha,h₃⟩
    by_cases h₄ : b≠p ∧ b≠r
    · exact ⟨b,hb,h₄⟩
    exact ⟨c,hc,by omega,by omega⟩
  obtain ⟨s,hs,he,hg⟩ := hs
  by_contra! hl
  have he' := Nat.mul_div_cancel' ht.2.1
  rw [show x/tieHalf x r=1 by omega,Nat.mul_one] at he'
  have ht' := (prime_iff.mp hs.prime).dvd_mul.mp hs.dvd
  have h₅ : ¬s∣p := by
    intro hh
    have := hs.prime.large
    exact he ((hp.factors _ hh).resolve_left (by omega))
  have hv' := ht'.resolve_left h₅
  rw [←he',tieHalf] at hv'
  exact hg (((prime_iff.mpr hv.1).factors _ ((prime_iff.mp hs.prime).dvd_of_dvd_pow hv')).resolve_left
    (by have := hs.prime.large;omega))

theorem Prior.tie_double_cost (h : Prior n) (hp : IsPrime p) (hi : 1< i)
    (hs : p*(tieStride p*i)≤v) (hn : v<n) : Q p i^2≤a v := by
  have ht := tie_stride hp
  have hp' := hp.large
  have hm := h.scale hp hi (by omega : 0<tieStride p) ht.2 (by omega)
  have hl := Nat.le_trans (Nat.div_le_self (a (p*i)) (a i))
    (term_mono (Nat.mul_le_mul_right i ht.1))
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul hm hl) (by rw [quot];exact term_mono hs)

end A211384Rounding
#print axioms A211384Rounding.tie_least_remainder
#print axioms A211384Rounding.Prior.tie_double_cost
