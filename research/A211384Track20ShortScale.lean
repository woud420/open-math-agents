import A211384Track20ShortControl

/-!
# A lower bound for the scale and an unconditional power of two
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
variable {e : ℕ}

theorem scale_floor (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2) :
    2237≤p ∧ p+1≤2*(a (d-1)/a (p-1)) := by
  have hd : 5000000<2*d := by by_contra! hh;exact bounded _ hh hu
  have hp₀ : 2237≤p := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show p≤2236 by omega) 2
    omega
  obtain ⟨m,hm⟩ := (shifted_half hp (by omega) hi).1
  have h₀ : (p-1)*(p+1)=2*(d-1) := by
    rw [mul_comm,show (p+1)*(p-1)=p^2-1 by simpa using (Nat.pow_two_sub_pow_two p 1).symm]
    omega
  have h₁ : p+1=2*m := Nat.eq_of_mul_eq_mul_left (by omega : 0<p-1)
    (by rw [h₀,hm,mul_left_comm])
  rw [hm,mul_comm (p-1),mult_eq,Nat.mul_div_cancel _ (pos _ (by omega : 0<p-1))]
  have := mult_lower (by omega : 0<p-1) m
  omega

theorem scale_two (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) :
    64∣a (d-1)/a (p-1) ∧ 64∣2^(k%e) := by
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have hp₀ := (scale_floor hu hp hi).1
  have h₁ := (jump64 hd hu hp hi hs).1
  have h₂ : 64∣a (d-1) := (show 64∣a 60 by
    rw [←table_eq _ (by decide) (by decide)]
    decide +kernel).trans (term_dvd (by omega : 60∣d-1))
  obtain ⟨f,j,_,_,ha',hj,_,h₇,_⟩ := two_shape hu hp hi hs
  have hef : e=f := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).injective (ha.symm.trans ha')
  subst f
  have h₃ : ¬2∣a (p-1) := by
    rw [OMA.A211384.prime_increment p (by omega) hp] at ha
    have : 0<e := by
      by_contra! h
      rw [show e=0 by omega,pow_zero] at ha
      have := pos _ (by omega : 0<p-1)
      omega
    have := dvd_pow_self 2 this.ne'
    omega
  have h₄ : Nat.Coprime 64 (a (p-1)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h₃).pow_left 6
  have h₅ := term_dvd (shifted_half hp (by omega) hi).1
  exact ⟨h₄.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' h₅]),
    pow_dvd_pow 2 (by omega : 6≤k%e)⟩

end A211384Track20
#print axioms A211384Track20.scale_floor
#print axioms A211384Track20.scale_two
