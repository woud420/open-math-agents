import A211384Track22RecoverLocate

/-!
# Loss of the quotient across a minimal possible gap between multiples
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem quotient_bend (he : a (p*(x+1)) = a (p*x)+d) (hu : d < Q p (x+1)) :
    Q p (x+1) < Q p x ∧ d+a (x+1) ≤ Q p x*(a (x+1)-a x) ∧
    a (x+1) ∣ Q p x*(a (x+1)-a x)-d := by
  have hg := increases x
  have ht : Q p (x+1) < Q p x := by
    by_contra! hh
    have hs := Nat.mul_le_mul_right (a x) hh
    rw [quot] at hs
    have hv := Nat.mul_le_mul_left (Q p (x+1)) (show a x+1 ≤ a (x+1) from hg)
    rw [Nat.mul_add,Nat.mul_one,quot] at hv
    omega
  have hs := Nat.mul_le_mul_right (a (x+1)) ht
  rw [Nat.succ_mul,quot] at hs
  rw [Nat.mul_sub,quot]
  refine ⟨ht,by omega,Q p x-Q p (x+1),?_⟩
  rw [Nat.mul_comm (a (x+1)),Nat.sub_mul,quot]
  omega

theorem quotient_gap_prime (he : a (p*(x+1)) = a (p*x)+d) (hu : d < Q p (x+1))
    (hi : (x+1).Prime) (hx : 2 ≤ x) :
    ∃ t, 0 < t ∧ Q p x = t*a (x+1)+d ∧ Q p (x+1) = t*a x+d := by
  obtain ⟨hl,ht,hr⟩ := quotient_bend he hu
  have hh := prime_step (prime_iff.mpr hi) (by omega)
  rw [Nat.add_sub_cancel] at hh
  rw [hh,Nat.add_sub_cancel_left,Nat.mul_one] at ht hr
  obtain ⟨t,hg⟩ := hr
  have hs : Q p x = t*a (x+1)+d := by rw [hh,Nat.mul_comm];omega
  have hv := positive (show 0 < x+1 by omega)
  refine ⟨t,by by_contra! hc;rw [show t=0 by omega,Nat.zero_mul] at hs;omega,hs,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hv
  rw [quot,he,←quot p x,hs,hh]
  ring

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.quotient_bend
#print axioms A211384Rounding.LastFall.quotient_gap_prime
