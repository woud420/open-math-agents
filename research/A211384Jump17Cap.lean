import A211384Jump17Double

/-!
# The first loss at four times a prime has bounded doubling quotients
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

theorem twenty (hl : FirstLow d) (hm : 200≤ m) (hd : 2*m<d)
    (he : ¬Earlier (2*d)) : 20*a m≤a (4*m) := by
  have h₁ := before_low hl (n:=m) (by omega) (by omega)
  have h₂ := before_low hl (n:=2*m) (by omega) (by omega)
  have h₃ := four_eighteen hm (by omega) he
  have h₄ : mult 4 m = mult 2 (2*m)*mult 2 m := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0< m))
    rw [mul_assoc,←mult_eq,←mult_eq,←mult_eq,show 2*(2*m)=4*m by omega]
  have h₅ : 20≤ mult 4 m := by
    by_cases h : mult 2 m=4
    · rw [h₄,h] at h₃ ⊢
      omega
    rw [h₄]
    exact Nat.mul_le_mul h₂ (show 5≤ mult 2 m by omega)
  rw [mult_eq]
  exact Nat.mul_le_mul_right _ h₅

theorem binary_four_cap (hl : FirstLow (4*q)) (hq : q.Prime) (he : ¬Earlier (8*q)) :
    2^128<2*q ∧ (mult 2 q=9 ∨ mult 2 q=15 ∨ mult 2 q=21 ∨ mult 2 q=27) ∧
    20*a (2*q-1)<18*a (2*q) ∧
    mult 2 (q-1)< mult 2 q ∧
    (mult 2 (2*q-1)=4 ∨ mult 2 (2*q-1)=5 ∨ mult 2 (2*q-1)=6) := by
  obtain ⟨_,_,hw,h₁,hodd⟩ := four_times hl hq he
  have hn := hl.large
  have hq₀ := pos q hq.pos
  have hm := pos (2*q) (show 0<2*q by omega)
  have hh : 2^128<2*q := by
    by_contra! hh
    have := forty_three (by omega) hh
    rw [show 4*(2*q)=8*q by omega] at this
    omega
  have h₂ := twenty hl (m:=2*q-1) (by omega) (by omega) (by rwa [show 2*(4*q)=8*q by omega])
  have h₃ := increasing (show 4*(2*q-1)<8*q by omega)
  have h₄ := greedy (2*q) (by omega)
  have h₅ := twice_modulus hq
  have h₆ := mult_eq 2 q
  have h₇ : mult 2 q<30 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a q)
    omega
  have h₈ := prime_multiple hq (by omega)
  have h₉ : ¬2∣mult 2 q := fun hh => hodd (by rw [h₆];exact dvd_mul_of_dvd_left hh _)
  have h₁₀ := before_low hl (n:=q) (by omega) (by omega)
  have h₁₁ := OMA.A211384.prime_increment q (by omega) hq
  have h₁₂ := increasing (show 2*(q-1)<2*q-1 by omega)
  have h₁₃ : q-1≤a (q-1) := increasing.id_le _
  have h₁₄ := increasing (show 2*(2*q-1)<4*q-1 by omega)
  have h₁₅ := increasing (show 2*(4*q-1)<8*q by omega)
  rw [mult_eq 2 (4*q-1),hw] at h₁₅
  have h₁₆ : mult 2 (q-1)< mult 2 q := by
    by_contra! h
    have h₀ := Nat.mul_le_mul_right (a (q-1)) h
    rw [←mult_eq] at h₀
    rw [h₁₁,mul_add,mul_one] at h₆
    have := Nat.mul_le_mul_right (a (q-1)) h₁₀
    omega
  have h₁₇ := before_low hl (n:=2*q-1) (by omega) (by omega)
  have h₁₈ : mult 2 (2*q-1)<7 := by
    by_contra! hy
    have h₀ := Nat.mul_le_mul_right (a (2*q-1)) hy
    rw [←mult_eq] at h₀
    have := Nat.mul_le_mul_right (a q) (show 9≤ mult 2 q by omega)
    omega
  exact ⟨hh,by omega,by omega,h₁₆,by omega⟩

end A211384Jump17
#print axioms A211384Jump17.twenty
#print axioms A211384Jump17.binary_four_cap
