import A211384Odd24Bound

namespace A211384Odd24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}
variable {K L H U V X Y Z B D j : ℕ}

/-- The previous gain over two steps cannot exceed the increase in
tripling quotient times the previous prime term. In particular that
quotient has to rise at the prime. -/
theorem triple (hu : Bad (2*d)) (hp : q.Prime) (hd : 2*d-1=3*q)
    (hr : mult 2 (d-1)< mult 2 d) :
    let R := a (2*d)-a (2*(d-1))
    let S := a (2*(d-1))-a (2*(d-2))
    mult 3 q+1≤R ∧ 6≤S ∧ S≤(mult 3 q-mult 3 (q-1))*a (q-1) ∧
    mult 3 (q-1)< mult 3 q := by
  intro R S
  have hn : 5000000<2*d := lt_of_not_ge fun h => bounded _ h hu
  obtain ⟨_,_,h₀,_⟩ := bounds hu hp hd hr
  have h₁ : mult 3 q*a q+1=a (2*d) := by rw [←mult_eq,hu.2.2.2.2,hd]
  have h₂ : mult 3 q<R+1 := Nat.lt_of_mul_lt_mul_right
    ((Nat.lt_add_one _).trans_le (h₁.trans_le h₀))
  have h₃ := odd_prime_mod hp (by omega)
  have h₄ := even_three (dvd_mul_right 2 d)
  have h₅ : mult 3 q%3=2 := by
    rw [←h₁] at h₄
    have h₄' : mult 3 q*a q%3=2 := by omega
    rwa [Nat.mul_mod,h₃,mul_one,Nat.mod_mod] at h₄'
  have h₆ := even_three (dvd_mul_right 2 (d-1))
  have h₇ := even_three (dvd_mul_right 2 (d-2))
  have h₈ := increasing (by omega : 2*(d-2)<2*(d-1))
  have h₉ : ¬4∣2*d := by
    intro h'
    have := four_even h'
    have := (by decide : 4∣a 3).trans (term_dvd (by omega : 3∣2*d-1))
    have := hu.2.2.2.2
    omega
  have := four_even (by omega : 4∣2*(d-1))
  have := (by decide : 2∣a 3).trans (term_dvd (by omega : 3∣2*(d-2)))
  have h₁₀ : mult 3 q+1≤R := by unfold R at *;omega
  have h₁₁ : 6≤S := by unfold S;omega
  have h₁₂ := OMA.A211384.prime_increment q (by omega) hp
  have h₁₃ : a (2*(d-2))=mult 3 (q-1)*a (q-1) := by
    rw [←mult_eq,show 2*(d-2)=3*(q-1) by omega]
  rw [h₁₂,mul_add,mul_one] at h₁
  unfold R at h₁₀
  unfold S at h₁₁ ⊢
  refine ⟨h₁₀,h₁₁,?_,Nat.lt_of_mul_lt_mul_right (a:=a (q-1)) ?_⟩
  · rw [Nat.sub_mul]
    omega
  omega

end A211384Odd24
#print axioms A211384Odd24.triple
