import A211384Track21CrossOdd

/-!
# The odd part of an even crossing
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19

theorem TopBase.cross_even_shape (h : TopBase 2 q z) (hc : CrossLast 2 q z 1 d)
    (hd : 2*z≤d) (hu : Odd u) (he : d=2^(i+1)*u) :
    (u.Prime ∧ 2^(i+1)≤z ∧ (2^(i+1)=z → u=q)) ∨
    (2^(i+1)*d≤z^2 ∧
      (2^(i+1)*d^2≤z^3 ∨ ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r≤t ∧ u=r*t ∧
        2^(i+1)*t≤z)) := by
  let b := 2^(i+1)
  change d=b*u at he
  have hb : 0<b := by unfold b;positivity
  have hu₁ : u≠1 := by
    intro hh
    rw [hh,mul_one] at he
    exact hc.no_high_two hd i he
  let r := u.minFac
  have hr : r.Prime := Nat.minFac_prime hu₁
  obtain ⟨t,ht⟩ := Nat.minFac_dvd u
  change u=r*t at ht
  have hr₂ : r≠2 := by
    obtain ⟨y,hy⟩ := hu
    intro h₀
    rw [h₀] at ht
    omega
  have hu₀ : 0<u := by obtain ⟨y,hy⟩ := hu;omega
  have h₀ : d=r*(b*t) := by rw [he,ht,mul_left_comm]
  have h₁ := h.small hc hr (.inr hr₂) h₀
  have h₂ : b*t≤z := by omega
  by_cases hp : u.Prime
  · have h₃ : u=r := by simpa [r] using hp.minFac_eq.symm
    have h₄ : d=r*b := by rw [he,h₃,mul_comm]
    have h₅ := h.small hc hr (.inr hr₂) h₄
    left
    change u.Prime ∧ b≤z ∧ (b=z → u=q)
    exact ⟨hp,by omega,by omega⟩
  have h₃ : r≤t := Nat.le_of_mul_le_mul_left
    (by rw [←ht,←sq];exact Nat.minFac_sq_le_self hu₀ hp) hr.pos
  right
  constructor
  · change b*d≤z^2
    rw [h₀,←mul_assoc,sq]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left b h₃).trans h₂) h₂
  by_cases hh : t.Prime
  · exact .inr ⟨r,t,hr,hh,h₃,ht,h₂⟩
  have ht₁ := hr.one_lt.trans_le h₃
  have h₄ : r≤t.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : t≠1)).one_lt
    ((Nat.minFac_dvd t).trans (by rw [ht];exact dvd_mul_left ..))
  have h₅ := (Nat.pow_le_pow_left h₄ 2).trans (Nat.minFac_sq_le_self (by omega) hh)
  left
  change b*d^2≤z^3
  rw [h₀,mul_pow,←mul_assoc,pow_succ z 2,mul_comm (z^2)]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left b h₅).trans h₂) (Nat.pow_le_pow_left h₂ 2)

end A211384Track20
#print axioms A211384Track20.TopBase.cross_even_shape
