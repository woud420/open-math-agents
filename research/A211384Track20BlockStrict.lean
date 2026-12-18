import A211384Track20BlockPowerTwo

/-!
# Coprime doubling quotients at even bases and a power of two exponent quotient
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
variable {e b : ℕ}

theorem coprime_drop (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2^b) :
    (mult 2 (d-1)).Coprime (mult 2 d) ∧ mult 2 d< mult 2 (d-1) := by
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have h₀ := binary_blocks hu hp hi Nat.prime_two hs ha ht
  have h₁ := (even_shape (by omega) (dvd_mul_right ..) hu.2.2.2.2 Nat.prime_two hs).2.1
  have h₂ : ¬2∣mult 2 d := by
    intro h
    have hx : 2∣a (2*d) := by rw [mult_eq];exact dvd_mul_of_dvd_left h _
    rw [hu.2.2.2.2,hs] at hx
    have := dvd_pow_self 2 (by omega : k≠0)
    omega
  have h₃ := Nat.prime_two.coprime_iff_not_dvd.mpr h₂
  have h₄ := (h₃.pow_left b).of_dvd_left h₀
  have h₅ := h₄.gcd_eq_one
  rw [Nat.gcd_eq_left (Nat.gcd_dvd_right ..)] at h₅
  refine ⟨h₅,lt_of_le_of_ne (nonincrease (by omega) Nat.prime_two hs hu) ?_⟩
  intro he
  rw [he,Nat.gcd_self] at h₅
  have := mult_lower (by omega : 0<d-1) 2
  omega

theorem two_lift (hr : r.Prime) (ho : k%2=1) (hd : 2^t∣r^k+1) :
    2^t∣r+1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₀ : ¬2∣r := by
      intro h
      have h₁ := (dvd_pow_self 2 (Nat.succ_ne_zero t)).trans hd
      have := dvd_pow h (by omega : k≠0)
      omega
    have h₁ := ih ((pow_dvd_pow 2 (Nat.le_succ _)).trans hd)
    have h₂ : 2^(t+1)∣r^(2*1)-1 := by
      rw [mul_one,show r^2-1=(r+1)*(r-1) by simpa using Nat.pow_two_sub_pow_two r 1,pow_succ]
      exact Nat.mul_dvd_mul h₁ (by omega)
    simpa using minus_plus hr.pos ho h₂ hd

theorem odd_drop (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e)
    (ht : k/e=2^b) (hm : mult 2 d=mult 2 (d-1)) :
    mult 2 d∣2^b ∧ ∃ t, 1≤t ∧ t≤b ∧ mult 2 d=2^t ∧ 2^t∣r+1 := by
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have h₀ := binary_blocks hu hp hi hr hs ha ht
  rw [←hm,Nat.gcd_self] at h₀
  obtain ⟨t,ht₀,ht₁⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h₀
  have h₁ := mult_lower (by omega : 0<d) 2
  have h₂ : 1≤t := by by_contra! h; rw [show t=0 by omega,pow_zero] at ht₁;omega
  have h₃ : 2^t∣r^k+1 := by rw [←hs,←hu.2.2.2.2,mult_eq,←ht₁];exact dvd_mul_right ..
  have h₄ := (even_shape (by omega) (dvd_mul_right ..) hu.2.2.2.2 hr hs).2.1
  exact ⟨h₀,t,h₂,ht₀,ht₁,two_lift hr h₄ h₃⟩

end A211384Track20
#print axioms A211384Track20.coprime_drop
#print axioms A211384Track20.two_lift
#print axioms A211384Track20.odd_drop
