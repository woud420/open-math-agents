import A211384Track20ShortExponent

/-!
# A lower bound from the preceding multiple of the prime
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
theorem half_row (hp : p.Prime) (hp₀ : 5≤p) (hi : 2*d-1=p^2)
    (hq : p=2*q+1) :
    let B := a (d-1)/a (p-1)
    a p*a q ∣ a (p*q) ∧ a q<B ∧ a p≤B*mult 2 q ∧
      a p*a q<a (d-1) := by
  intro B
  have h₀ : a p=a (p-1)+1 := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : a q∣a (p-1) := term_dvd (by rw [hq,Nat.add_sub_cancel];exact dvd_mul_left ..)
  have h₂ : (a p).Coprime (a (p-1)) := by
    rw [h₀,Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  have h₃ := (h₂.of_dvd_right h₁).mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right p q)) (term_dvd (dvd_mul_left q p))
  have h₄ : a p*a q<a (d-1) := by
    have h₅ : p*q<d-1 := by
      have : 0<p^2 := pow_pos hp.pos _
      have h : p^2=2*d-1 := hi.symm
      have : 2*(p*q)+p=p^2 := by rw [hq];ring
      omega
    exact (Nat.le_of_dvd (pos _ (Nat.mul_pos hp.pos (by omega))) h₃).trans_lt (increasing h₅)
  have h₅ : a (d-1)=a (p-1)*B :=
    (Nat.mul_div_cancel' (term_dvd (shifted_half hp (by omega) hi).1)).symm
  have h₆ : a q<B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a (p-1))
    rw [←h₅]
    exact (Nat.mul_le_mul_right _ (by omega : a (p-1)≤a p)).trans_lt h₄
  have h₇ : a (p-1)=a q*mult 2 q := by rw [hq,Nat.add_sub_cancel,mult_eq,mul_comm]
  have h₈ := Nat.mul_lt_mul_of_pos_right h₆ (lt_of_lt_of_le (by decide) (mult_lower
    (by omega : 0<q) 2))
  exact ⟨h₃,h₆,by omega,h₄⟩

end A211384Track20
#print axioms A211384Track20.half_row
