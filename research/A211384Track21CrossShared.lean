import A211384Track21CrossDyadic

/-!
# Two coprime reduced quotients with a common factor forced at the endpoint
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

theorem CrossLast.end_factor (hc : CrossLast 2 q (2^(i+1)) 1 d)
    (hd : d=q*2^(i+1)) :
    mult q (2^(i+1))=(mult q (2^i)/factorG 2 q (2^i))*(a d/M d) := by
  have ht := hc.size
  have hh := (hc.ratio hc.source.hq (hd.trans (mul_comm ..))).1
  have h₀ : d/2=q*2^i := by rw [hd,pow_succ,←mul_assoc];omega
  have hg : 0<factorG 2 q (2^i) := Nat.gcd_pos_of_pos_left _
    (Nat.zero_lt_two.trans_le (mult_lower (by positivity) 2))
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [←mul_assoc,Nat.mul_div_cancel' (show factorG 2 q (2^i)∣mult q (2^i) from Nat.gcd_dvd_right ..)]
  apply Nat.eq_of_mul_eq_mul_right (pos _ (by positivity : 0<(2:ℕ)^(i+1)))
  rw [mul_assoc (factorG ..),←mult_eq,←hd]
  nth_rw 1 [←Nat.mul_div_cancel' (modulus_dvd ht)]
  rw [←mul_assoc,hh,h₀,mult_eq q (2^i),pow_succ',mult_eq 2 (2^i)]
  ring

theorem CrossLast.end_share (hc : CrossLast 2 q (2^(i+1)) 1 d)
    (hd : d=q*2^(i+1)) :
    ¬Nat.Coprime (mult 2 (2^(i+1))) (mult q (2^i)/factorG 2 q (2^i)) ∧
    Nat.Coprime (mult 2 (2^i)/factorG 2 q (2^i)) (mult q (2^i)/factorG 2 q (2^i)) := by
  have hg : 0<factorG 2 q (2^i) := Nat.gcd_pos_of_pos_left _
    (Nat.zero_lt_two.trans_le (mult_lower (by positivity) 2))
  refine ⟨?_,Nat.coprime_div_gcd_div_gcd hg⟩
  intro h
  have h₀ : factorG 2 q (2^(i+1))∣mult q (2^(i+1)) := Nat.gcd_dvd_right ..
  rw [hc.end_factor hd] at h₀
  have h₁ := (h.of_dvd_left (show factorG 2 q (2^(i+1))∣mult 2 (2^(i+1)) from
    Nat.gcd_dvd_left ..)).dvd_of_dvd_mul_left h₀
  have h₂ : 0<a d/M d := Nat.div_pos (Nat.le_of_dvd (pos d (by have := hc.size;omega))
    (modulus_dvd hc.size)) (modulus_pos hc.size)
  have h₃ := Nat.le_of_dvd h₂ h₁
  subst d
  exact hc.end_loss.2.2.not_ge h₃

end A211384Track20
#print axioms A211384Track20.CrossLast.end_factor
#print axioms A211384Track20.CrossLast.end_share
