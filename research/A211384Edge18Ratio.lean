import A211384Edge18Interior
import A211384ShortBinaryHigh

/-!
# Growth before the first bad step and the two possible binary multipliers
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Universal.Budget
variable (h : A211384Six18.window 0 15000)
include h

theorem four_prior (hm : 200≤ m) (he : ¬Earlier (4*m)) : 28*a m < a (4*m) := by
  rcases le_total m (2^128) with hh|hh
  · have := forty_three hm hh
    have := pos m (by omega)
    omega
  have he' : ¬Earlier (4*m-1) := fun ⟨i,hi,hb⟩ => he ⟨i,by omega,hb⟩
  exact (fourth_interior h hh he').trans (increasing (by omega))

theorem doubled_floor (hm : 4≤ m) (hv : mult 2 (2*m)=2) (he : ¬Earlier (4*m)) :
    15≤ mult 2 m := by
  have := low_double (by omega) hv
  have hh := four_prior h (by omega) he
  rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv,mult_eq 2 m] at hh
  exact Nat.lt_of_mul_lt_mul_right (show 14*a m< mult 2 m*a m by omega)

theorem small_cover (hc : CofactorCover m B) (hm : 4≤ m) (hb : 0<B) (hb' : B≤14)
    (hv : mult 2 (2*m)=2) (hw : 2 < mult 2 (2*m-1)) (he : ¬Earlier (4*m)) :
    8≤B ∧ M (2*m)=B*a m ∧ a (2*m)=2*B*a m ∧ mult 2 (2*m-1)=3 ∧
    M (2*m)≤a (2*m-1) ∧ 3*a (2*m-1)<4*M (2*m) := by
  have hx := doubled_floor h hm hv he
  rcases hc.ratio hm hv hw with ⟨_,hd⟩|⟨ha,hq,hl,hu,hd⟩
  · have := Nat.le_of_dvd hb hd
    omega
  have hh := Nat.le_of_dvd (by omega : 0<2*B) hd
  obtain ⟨u,hu'⟩ := hd
  have heq : mult 2 m = 2*B := by
    by_cases hk : u<2
    · interval_cases u <;> omega
    have := Nat.mul_le_mul_left (mult 2 m) (show 2≤u by omega)
    omega
  have h₁ := mult_eq 2 m
  rw [heq] at h₁
  exact ⟨by omega,by rw [mul_assoc] at h₁;omega,h₁,hq,hl,hu⟩

theorem case64 (hq : q.Prime) (hv : mult 2 (64*q)=2) (hw : 2< mult 2 (64*q-1))
    (he : ¬Earlier (128*q)) :
    M (64*q)=14*a (32*q) ∧ a (64*q)=28*a (32*q) ∧
    mult 2 (64*q-1)=3 ∧ 9∣mult q 32 ∧ (mult q 32).Coprime 14 := by
  have := hq.two_le
  have hc := cover_pow_prime hq 5
  rw [show mult 2 (2^5)=14 by decide +kernel,show 2^5=32 by decide] at hc
  have heq : 64*q=2*(32*q) := by omega
  have heq' : 128*q=4*(32*q) := by omega
  obtain ⟨_,ha,hb,hd,_⟩ := small_cover h hc (by omega) (by decide) le_rfl
    (by rwa [←heq]) (by rwa [←heq]) (by rwa [←heq'])
  rw [←heq] at ha hb hd
  have ht : TwoBases 2 q 32 := raised Nat.prime_two hq 5
  have hg := top_eq ht
  rw [show 2*q*32=64*q by omega,show q*32=32*q by omega,ha] at hg
  have he₁ := Nat.eq_of_mul_eq_mul_right (pos _ (show 0<32*q by omega)) hg
  unfold top missing at he₁
  rw [show mult 2 32=14 by decide +kernel] at he₁
  have he₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left 14 (mult q 32))
  rw [←he₁] at he₂
  exact ⟨ha,hb,hd,(at64 hq hv hw he).2.1,Nat.coprime_comm.mp (by
    rw [Nat.coprime_iff_gcd_eq_one];omega)⟩

end A211384Edge18
#print axioms A211384Edge18.four_prior
#print axioms A211384Edge18.doubled_floor
#print axioms A211384Edge18.small_cover
#print axioms A211384Edge18.case64
