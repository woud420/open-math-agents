import A211384Bit19Local
import A211384Bit19Thirteen

/-!
# Binary covers at every drop and the exceptional case at 64 times a prime
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem preceding (h : Four) (hm : 4≤ m) (hv : mult 2 (2*m)=2) : 15≤ mult 2 m := by
  have hg := low_double (by omega) hv
  have ht := four_start h (by omega : 10≤ m)
  rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv,mult_eq 2 m] at ht
  exact Nat.le_of_mul_le_mul_right (show 15*a m ≤ mult 2 m*a m by omega) (pos _ (by omega))

theorem cover (h : Four) (hc : CofactorCover m B) (hm : 4≤ m) (hb : 0<B)
    (hv : mult 2 (2*m)=2) (hw : 2 < mult 2 (2*m-1)) :
    8≤B ∧ (B≤14 → M (2*m)=B*a m ∧ a (2*m)=2*B*a m ∧ mult 2 (2*m-1)=3 ∧
    M (2*m)≤a (2*m-1) ∧ 3*a (2*m-1)<4*M (2*m)) := by
  have hx := preceding h hm hv
  rcases hc.ratio hm hv hw with ⟨_,hd⟩|⟨ha,hq,hl,hu,hd⟩
  · have := Nat.le_of_dvd hb hd
    omega
  have hh := Nat.le_of_dvd (by omega : 0<2*B) hd
  refine ⟨by omega,fun hb' => ?_⟩
  obtain ⟨u,hu'⟩ := hd
  have heq : mult 2 m = 2*B := by
    by_cases hk : u<2
    · interval_cases u <;> omega
    have := Nat.mul_le_mul_left (mult 2 m) (show 2≤u by omega)
    omega
  have h₁ := mult_eq 2 m
  rw [heq] at h₁
  exact ⟨by rw [mul_assoc] at h₁;omega,h₁,hq,hl,hu⟩

theorem binary (h : Four) (hq : q.Prime) (hr : r≤4) (hd : 8≤2*(2^r*q))
    (hv : mult 2 (2*(2^r*q))=2) (hw : 2 < mult 2 (2*(2^r*q)-1)) : False := by
  have hc := cover_pow_prime hq r
  have hb : 0 < mult 2 (2^r) ∧ mult 2 (2^r) ≤ 5 := by interval_cases r <;> decide +kernel
  have := (cover h hc (by omega) hb.1 hv hw).1
  omega

open A211384Universal.Budget

theorem at64 (h : Four) (hq : q.Prime) (hv : mult 2 (64*q)=2) (hw : 2< mult 2 (64*q-1)) :
    M (64*q)=14*a (32*q) ∧ a (64*q)=28*a (32*q) ∧
    mult 2 (64*q-1)=3 ∧ 9∣mult q 32 ∧ (mult q 32).Coprime 14 := by
  have := hq.two_le
  have hc := cover_pow_prime hq 5
  rw [show mult 2 (2^5)=14 by decide +kernel,show 2^5=32 by decide] at hc
  have heq : 64*q=2*(32*q) := by omega
  obtain ⟨ha,hb,hd,_⟩ := (cover h hc (by omega) (by decide)
    (by rwa [←heq]) (by rwa [←heq])).2 le_rfl
  rw [←heq] at ha hb hd
  have ht : TwoBases 2 q 32 := raised Nat.prime_two hq 5
  have hg := top_eq ht
  rw [show 2*q*32=64*q by omega,show q*32=32*q by omega,ha] at hg
  have he₁ := Nat.eq_of_mul_eq_mul_right (pos _ (show 0<32*q by omega)) hg
  unfold top missing at he₁
  rw [show mult 2 32=14 by decide +kernel] at he₁
  have he₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left 14 (mult q 32))
  rw [←he₁] at he₂
  have hx := term_dvd (dvd_mul_right 128 q)
  have he : a 128=252*a 32 := by
    rw [←table_eq 128 (by decide) (by decide),←table_eq 32 (by decide) (by decide)]
    decide +kernel
  rw [he,show 128*q=2*(64*q) by omega,mult_eq 2 (64*q),hv,hb,mul_comm 32 q,
    mult_eq q 32,←mul_assoc,←mul_assoc] at hx
  have hh := Nat.dvd_of_mul_dvd_mul_right (pos 32 (by decide)) hx
  exact ⟨ha,hb,hd,by omega,Nat.coprime_comm.mp (by rw [Nat.coprime_iff_gcd_eq_one];omega)⟩

end A211384Bit19
#print axioms A211384Bit19.preceding
#print axioms A211384Bit19.cover
#print axioms A211384Bit19.binary
#print axioms A211384Bit19.at64
